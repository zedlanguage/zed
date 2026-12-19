//! Strictly iterative `O(V + E)` bottom-up Superword-Level Parallelism (SLP)
//! isomorphic scalar-op and contiguous memory-op pack planner (`R7-02b/simd-vec`).
//!
//! Packs straight-line isomorphic pure scalar operations (`f64`/`f32`/`i64`/`i32`)
//! and contiguous unit-stride `f64`/`f32`/`i64` array loads/stores into `2`/`4`/`8`-lane
//! SIMD packs with zero intra-pack data dependencies, strictly `O(V + E)`
//! complexity, and deterministic canonical tie-breaking.

#![forbid(unsafe_code)]

mod mem;

use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
    validate_module,
};

use super::types::{SLP_PLAN_DOMAIN, SimdElemKind, SimdTargetSpec, VecError};
use mem::{
    classify_mem_slp, emit_contiguous_mem_packs, inputs_match_elem_type, producer_affinity_key,
};

/// Isomorphic scalar primitive operation eligible for SLP lane packing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlpPackOp {
    /// IEEE `f64` addition.
    AddF64,
    /// IEEE `f64` subtraction.
    SubF64,
    /// IEEE `f64` multiplication.
    MulF64,
    /// IEEE `f32` addition.
    AddF32,
    /// IEEE `f32` subtraction.
    SubF32,
    /// IEEE `f32` multiplication.
    MulF32,
    /// Signed `i64` addition.
    AddI64,
    /// Signed `i64` subtraction.
    SubI64,
    /// Signed `i64` multiplication.
    MulI64,
    /// Bitwise `i64` AND.
    BitAndI64,
    /// Bitwise `i64` OR.
    BitOrI64,
    /// Bitwise `i64` XOR.
    BitXorI64,
    /// Contiguous unit-stride `f64` array load.
    LoadF64,
    /// Contiguous unit-stride `i64` array load.
    LoadI64,
    /// Contiguous unit-stride `f64` array store.
    StoreF64,
    /// Contiguous unit-stride `i64` array store.
    StoreI64,
    /// Contiguous unit-stride `f32` array load.
    LoadF32,
    /// Contiguous unit-stride `f32` array store.
    StoreF32,
}

impl SlpPackOp {
    /// Element carrier type of this SLP pack operation.
    #[inline]
    #[must_use]
    pub const fn elem(self) -> SimdElemKind {
        match self {
            Self::AddF64 | Self::SubF64 | Self::MulF64 | Self::LoadF64 | Self::StoreF64 => {
                SimdElemKind::F64
            }
            Self::AddF32 | Self::SubF32 | Self::MulF32 | Self::LoadF32 | Self::StoreF32 => {
                SimdElemKind::F32
            }
            Self::AddI64
            | Self::SubI64
            | Self::MulI64
            | Self::BitAndI64
            | Self::BitOrI64
            | Self::BitXorI64
            | Self::LoadI64
            | Self::StoreI64 => SimdElemKind::I64,
        }
    }

    /// Stable canonical byte discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::AddF64 => 1,
            Self::SubF64 => 2,
            Self::MulF64 => 3,
            Self::AddF32 => 4,
            Self::SubF32 => 5,
            Self::MulF32 => 6,
            Self::AddI64 => 7,
            Self::SubI64 => 8,
            Self::MulI64 => 9,
            Self::BitAndI64 => 10,
            Self::BitOrI64 => 11,
            Self::BitXorI64 => 12,
            Self::LoadF64 => 13,
            Self::LoadI64 => 14,
            Self::StoreF64 => 15,
            Self::StoreI64 => 16,
            Self::LoadF32 => 17,
            Self::StoreF32 => 18,
        }
    }
}

/// One packed group of `lanes` (`2`, `4`, or `8`) dependency-free isomorphic ops.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpPack {
    /// Region owning all packed scalar nodes.
    pub region: RegionId,
    /// Topological level inside `region` (guarantees zero intra-pack edges).
    pub topo_depth: u32,
    /// Isomorphic scalar operation shared by every lane.
    pub op: SlpPackOp,
    /// Exact SIMD lane width (`2`, `4`, or `8`).
    pub lanes: u8,
    /// Packed RVSDG nodes in canonical lane order.
    pub nodes: Vec<NodeId>,
    /// Output SSA values corresponding 1-to-1 with `nodes`.
    pub outputs: Vec<ValueId>,
}

/// Complete `O(V + E)` SLP packing plan for a [`ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpPackPlan {
    /// Target SIMD specification.
    pub target: SimdTargetSpec,
    /// Whether `@cryptosafe` float restrictions were enforced.
    pub is_cryptosafe: bool,
    /// Emitted SIMD packs in deterministic `(region, topo_depth, op, lane-affinity)` order.
    pub packs: Vec<SlpPack>,
    /// Total scalar nodes packed into SIMD vector ops.
    pub packed_nodes: usize,
    /// Total candidate nodes left scalar (insufficient peers, scalar target, or guarded).
    pub skipped_nodes: usize,
    /// Canonical framed BLAKE3 digest over the full SLP plan.
    pub plan_digest: [u8; 32],
}

fn classify_slp_op(op: PrimOp, ty: &ZirType) -> Option<SlpPackOp> {
    match (op, ty) {
        (PrimOp::Add, ZirType::F64) => Some(SlpPackOp::AddF64),
        (PrimOp::Sub, ZirType::F64) => Some(SlpPackOp::SubF64),
        (PrimOp::Mul, ZirType::F64) => Some(SlpPackOp::MulF64),
        (PrimOp::Add, ZirType::F32) => Some(SlpPackOp::AddF32),
        (PrimOp::Sub, ZirType::F32) => Some(SlpPackOp::SubF32),
        (PrimOp::Mul, ZirType::F32) => Some(SlpPackOp::MulF32),
        (PrimOp::Add, ZirType::Int) => Some(SlpPackOp::AddI64),
        (PrimOp::Sub, ZirType::Int) => Some(SlpPackOp::SubI64),
        (PrimOp::Mul, ZirType::Int) => Some(SlpPackOp::MulI64),
        (PrimOp::BitAnd, ZirType::Int) => Some(SlpPackOp::BitAndI64),
        (PrimOp::BitOr, ZirType::Int) => Some(SlpPackOp::BitOrI64),
        (PrimOp::BitXor, ZirType::Int) => Some(SlpPackOp::BitXorI64),
        _ => None,
    }
}

#[derive(Default)]
pub(super) struct SlpAcc {
    packs: Vec<SlpPack>,
    packed_nodes: usize,
    skipped_nodes: usize,
}

pub(super) fn emit_packs_for_bucket(
    rid: RegionId,
    depth: u32,
    op: SlpPackOp,
    max_lanes: usize,
    items: &[(NodeId, ValueId)],
    acc: &mut SlpAcc,
) {
    let mut pos = 0usize;
    let total = items.len();
    while total - pos >= 2 {
        let rem = total - pos;
        let width = if max_lanes >= 8 && rem >= 8 {
            8usize
        } else if max_lanes >= 4 && rem >= 4 {
            4usize
        } else {
            2usize
        };
        let slice = &items[pos..(pos + width)];
        let mut nodes = Vec::with_capacity(width);
        let mut outputs = Vec::with_capacity(width);
        for &(nid, vid) in slice {
            nodes.push(nid);
            outputs.push(vid);
        }
        acc.packs.push(SlpPack {
            region: rid,
            topo_depth: depth,
            op,
            lanes: width as u8,
            nodes,
            outputs,
        });
        acc.packed_nodes += width;
        pos += width;
    }
    acc.skipped_nodes += total - pos;
}

/// Strictly iterative `O(V + E)` Kahn topological depth computation over all
/// intra-region data dependencies, independent of `reg.nodes` storage order.
fn compute_region_topo_depths(module: &ZirModule, rid: RegionId, nodes: &[NodeId]) -> Vec<u32> {
    let k = nodes.len();
    let mut local_idx: FastHashMap<NodeId, usize> = FastHashMap::default();
    local_idx.reserve(k);
    for (idx, &nid) in nodes.iter().enumerate() {
        local_idx.insert(nid, idx);
    }
    let mut indeg = vec![0u32; k];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
    for (dst, &nid) in nodes.iter().enumerate() {
        if let Some(ins) = module.node_inputs(nid) {
            for &iv in ins {
                if let Some(vdef) = module.values.get(iv)
                    && vdef.region == rid
                    && let ValueOrigin::NodeOutput { node: src_nid, .. } = vdef.origin
                    && let Some(&src) = local_idx.get(&src_nid)
                    && src != dst
                {
                    adj[src].push(dst);
                    indeg[dst] += 1;
                }
            }
        }
    }
    let mut depths = vec![0u32; k];
    let mut queue = Vec::with_capacity(k);
    for (idx, &d) in indeg.iter().enumerate() {
        if d == 0 {
            queue.push(idx);
        }
    }
    let mut head = 0usize;
    while head < queue.len() {
        let u = queue[head];
        head += 1;
        let next_depth = depths[u].saturating_add(1);
        for &v in &adj[u] {
            depths[v] = depths[v].max(next_depth);
            indeg[v] -= 1;
            if indeg[v] == 0 {
                queue.push(v);
            }
        }
    }
    depths
}

fn slp_elem_blocked(
    nid: NodeId,
    fact: &EdgeFact,
    elem: SimdElemKind,
    target: SimdTargetSpec,
    is_cryptosafe: bool,
    non_affine_nodes: &FastHashSet<NodeId>,
) -> bool {
    non_affine_nodes.contains(&nid)
        || fact.purity == Purity::Impure
        || ((is_cryptosafe || target.is_cryptosafe_target) && elem.is_float())
        || (elem == SimdElemKind::F64 && !target.supports_f64)
        || target.lanes_for(elem) < 2
}

type ArithBuckets = FastHashMap<(u32, SlpPackOp), Vec<(NodeId, ValueId)>>;
type MemKey = (u32, SlpPackOp, ValueId, Option<ValueId>);
type MemBuckets = FastHashMap<MemKey, Vec<(i64, NodeId, ValueId)>>;

#[expect(clippy::too_many_arguments, reason = "internal bucket flush helper")]
fn flush_region_buckets(
    module: &ZirModule,
    rid: RegionId,
    target: SimdTargetSpec,
    mut bucket_keys: Vec<(u32, SlpPackOp)>,
    mut buckets: ArithBuckets,
    mut mem_keys: Vec<MemKey>,
    mut mem_buckets: MemBuckets,
    acc: &mut SlpAcc,
) {
    bucket_keys.sort_unstable();
    for key in bucket_keys {
        if let Some(items) = buckets.get_mut(&key) {
            items.sort_unstable_by_key(|&(nid, _)| producer_affinity_key(module, nid));
            emit_packs_for_bucket(
                rid,
                key.0,
                key.1,
                target.lanes_for(key.1.elem()),
                items,
                acc,
            );
        }
    }
    mem_keys.sort_unstable();
    for key in mem_keys {
        if let Some(items) = mem_buckets.get_mut(&key) {
            emit_contiguous_mem_packs(
                rid,
                key.0,
                key.1,
                target.lanes_for(key.1.elem()),
                items,
                acc,
            );
        }
    }
}

fn push_bucket<K: Eq + std::hash::Hash + Copy, V>(
    map: &mut FastHashMap<K, Vec<V>>,
    keys: &mut Vec<K>,
    key: K,
    val: V,
) {
    map.entry(key)
        .or_insert_with(|| {
            keys.push(key);
            Vec::new()
        })
        .push(val);
}

fn pack_single_region(
    module: &ZirModule,
    rid: RegionId,
    target: SimdTargetSpec,
    is_cryptosafe: bool,
    non_affine_nodes: &FastHashSet<NodeId>,
    acc: &mut SlpAcc,
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    let depths = compute_region_topo_depths(module, rid, &reg.nodes);
    let mut buckets: ArithBuckets = FastHashMap::default();
    let mut bucket_keys: Vec<(u32, SlpPackOp)> = Vec::new();
    let mut mem_buckets: MemBuckets = FastHashMap::default();
    let mut mem_keys: Vec<MemKey> = Vec::new();
    for (idx, &nid) in reg.nodes.iter().enumerate() {
        let Some(NodeKind::Prim(prim)) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let Some(&[out_vid]) = module.node_outputs(nid) else {
            continue;
        };
        let Some(fact) = module.edge_fact(out_vid) else {
            continue;
        };
        if let Some(op) = classify_slp_op(prim, &fact.ty)
            && inputs_match_elem_type(module, nid, prim, fact)
        {
            if slp_elem_blocked(
                nid,
                fact,
                op.elem(),
                target,
                is_cryptosafe,
                non_affine_nodes,
            ) {
                acc.skipped_nodes += 1;
            } else {
                push_bucket(
                    &mut buckets,
                    &mut bucket_keys,
                    (depths[idx], op),
                    (nid, out_vid),
                );
            }
        } else if let Some((md, op, arr, base, off)) =
            classify_mem_slp(module, rid, nid, prim, depths[idx], fact)
        {
            if slp_elem_blocked(
                nid,
                fact,
                op.elem(),
                target,
                is_cryptosafe,
                non_affine_nodes,
            ) {
                acc.skipped_nodes += 1;
            } else {
                push_bucket(
                    &mut mem_buckets,
                    &mut mem_keys,
                    (md, op, arr, base),
                    (off, nid, out_vid),
                );
            }
        }
    }
    flush_region_buckets(
        module,
        rid,
        target,
        bucket_keys,
        buckets,
        mem_keys,
        mem_buckets,
        acc,
    );
}

/// Strictly iterative `O(V + E)` bottom-up SLP pack planner across every region
/// in `module` with deterministic canonical tie-breaking.
pub fn plan_module_slp_packs(
    module: &ZirModule,
    target: SimdTargetSpec,
    is_cryptosafe: bool,
) -> Result<SlpPackPlan, VecError> {
    validate_module(module)?;
    let mut non_affine_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine_nodes.insert(r.node);
        }
    }

    let eff_crypto = is_cryptosafe || !module.cryptosafe_funcs.is_empty();
    let mut acc = SlpAcc::default();
    for (rid, _) in module.regions.iter_enumerated() {
        pack_single_region(module, rid, target, eff_crypto, &non_affine_nodes, &mut acc);
    }

    let mut h = Hasher::with_domain(SLP_PLAN_DOMAIN);
    h.write_bytes(&[target.isa.tag(), u8::from(eff_crypto)]);
    h.write_u32(u32::from(target.vector_bits));
    h.write_u64(acc.packs.len() as u64);
    for p in &acc.packs {
        h.write_u32(p.region.0);
        h.write_u32(p.topo_depth);
        h.write_bytes(&[p.op.tag(), p.lanes]);
        for &nid in &p.nodes {
            h.write_u32(nid.0);
        }
    }
    h.write_u64(acc.skipped_nodes as u64);

    Ok(SlpPackPlan {
        target,
        is_cryptosafe: eff_crypto,
        packs: acc.packs,
        packed_nodes: acc.packed_nodes,
        skipped_nodes: acc.skipped_nodes,
        plan_digest: *h.finish().as_bytes(),
    })
}

#[cfg(test)]
mod f32_struct_tests;
#[cfg(test)]
mod loop_plan_cov_tests;
