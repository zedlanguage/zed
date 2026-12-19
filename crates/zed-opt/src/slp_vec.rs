//! Strict-IEEE Horizontal Superword-Level Parallelism (SLP) Tree Matcher,
//! Cost Model & Planner (`Wave O4-A / P1-1`, `O(V + E)`).
//!
//! Scans straight-line pure acyclic ZIR regions (`Function`, `ThetaBody`,
//! `GammaBranch`, `Lambda`) for isomorphic 2-lane (`f64x2`/`i64x2`) and
//! 4-lane (`f32x4`/`i32x4`/`f64x4`/`i64x4` when `vector_bits >= 256`) trees of
//! independent side-effect-free arithmetic operations and contiguous loads/stores
//! while enforcing:
//! - **Zero FMA contraction**: `a * b + c` remains separate `Mul` and `Add`
//!   packs (bit-identical IEEE-754 results for `-0.0`, subnormals, `±Inf`, `NaN`).
//! - **Zero reassociation**: lane operand order is never reordered.
//! - **Zero `#secret` gathers & `@cryptosafe` safety**: forbids float packs,
//!   variable-latency `Div`/`Sqrt`, and `#secret`-tainted gathers/lanes.
//! - **Strict `i64` overflow safety**: packs `Add`/`Sub`/`Mul`/`Neg`/`Abs`
//!   only when `DomainSummary` statically proves no signed 64-bit overflow.
//! - **Strict profitability floor**: emits a connected SLP tree only when
//!   `vector_cost + insert_cost + extract_cost + min_profit_margin <= scalar_cost`.
//! - **Bounded tree depth (`<= 16`) & pack width (`<= 4`)**: strictly `O(V + E)`.

#![forbid(unsafe_code)]

mod affinity;
mod analyze;
mod iso;
mod mem;
mod score;

use zed_hash::{FastHashSet, Hasher};
use zed_num::Int;
use zed_zir::{
    DomainSummary, EdgeFact, NodeId, NodeKind, RegionId, ValueId, ZirModule, validate_module,
};

use crate::vectorize::{SimdElemKind, SimdTargetSpec, VecError};

use analyze::{PlanAcc, plan_region_slp};

/// Canonical BLAKE3 domain tag for [`SlpModulePlan::plan_digest`].
pub const SLP_VEC_PLAN_DOMAIN: &str = "zed.opt.slp_vec_plan.v1";

/// Hard upper bound on connected SLP tree depth (`O(V + E)` worst-case guarantee).
pub const MAX_SLP_TREE_DEPTH: usize = 16;

/// Hard upper bound on horizontal SIMD lane width per SLP pack.
pub const MAX_SLP_LANES: usize = 4;

/// Side-effect-free arithmetic/bitwise operation eligible for horizontal SLP packing.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SlpOp {
    /// Strict IEEE `fadd` or proved-no-overflow `iadd`.
    Add,
    /// Strict IEEE `fsub` or proved-no-overflow `isub`.
    Sub,
    /// Strict IEEE `fmul` or proved-no-overflow `imul`.
    Mul,
    /// Strict IEEE `fdiv` (float only; variable-latency).
    Div,
    /// Strict IEEE `sqrt` via `IntrinsicId::MathSqrt` (float only; variable-latency).
    Sqrt,
    /// Strict IEEE `fneg` or proved-no-overflow `ineg`.
    Neg,
    /// Strict IEEE `fabs` or proved-no-overflow `iabs`.
    Abs,
    /// Bitwise AND on machine-word `i64`.
    BitAnd,
    /// Bitwise OR on machine-word `i64`.
    BitOr,
    /// Bitwise XOR on machine-word `i64`.
    BitXor,
    /// Contiguous 2-lane or 4-lane `FlatF64`/`FlatI64` element vector load.
    VecLoad,
    /// Contiguous 2-lane or 4-lane `FlatF64`/`FlatI64` element vector store.
    VecStore,
}

impl SlpOp {
    /// Operand arity (`1` for unary `Sqrt`/`Neg`/`Abs`, `2` for binary ops, `3` for `VecStore`).
    #[inline]
    #[must_use]
    pub const fn arity(self) -> usize {
        match self {
            Self::Sqrt | Self::Neg | Self::Abs => 1,
            Self::Add
            | Self::Sub
            | Self::Mul
            | Self::Div
            | Self::BitAnd
            | Self::BitOr
            | Self::BitXor
            | Self::VecLoad => 2,
            Self::VecStore => 3,
        }
    }

    /// Returns `true` for variable-latency ops (`Div`, `Sqrt`) banned under `@cryptosafe`.
    #[inline]
    #[must_use]
    pub const fn is_var_latency(self) -> bool {
        matches!(self, Self::Div | Self::Sqrt)
    }

    /// Returns `true` for memory vector ops (`VecLoad`, `VecStore`) banned under `@cryptosafe`.
    #[inline]
    #[must_use]
    pub const fn is_memory(self) -> bool {
        matches!(self, Self::VecLoad | Self::VecStore)
    }

    /// Returns `true` for signed `i64` ops that require static `elide_overflow` proof.
    #[inline]
    #[must_use]
    pub const fn needs_i64_overflow_proof(self) -> bool {
        matches!(
            self,
            Self::Add | Self::Sub | Self::Mul | Self::Neg | Self::Abs
        )
    }

    /// Estimated scalar hardware cost per lane in abstract uop/latency units.
    #[inline]
    #[must_use]
    pub const fn scalar_unit_cost(self) -> u32 {
        match self {
            Self::Add | Self::Sub | Self::Mul => 4,
            Self::Div => 14,
            Self::Sqrt => 16,
            Self::Neg | Self::Abs | Self::BitAnd | Self::BitOr | Self::BitXor => 2,
            Self::VecLoad => 5,
            Self::VecStore => 6,
        }
    }

    /// Stable canonical byte discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Sub => 2,
            Self::Mul => 3,
            Self::Div => 4,
            Self::Sqrt => 5,
            Self::Neg => 6,
            Self::Abs => 7,
            Self::BitAnd => 8,
            Self::BitOr => 9,
            Self::BitXor => 10,
            Self::VecLoad => 11,
            Self::VecStore => 12,
        }
    }
}

/// Configuration controlling strict-IEEE horizontal SLP planning.
#[derive(Clone, Debug)]
pub struct SlpConfig {
    /// Target SIMD ISA specification (`vector_bits`, `supports_f64`, etc.).
    pub target: SimdTargetSpec,
    /// Global `@cryptosafe` override (in addition to `module.cryptosafe_funcs`).
    pub is_cryptosafe: bool,
    /// Explicit `#secret`-tainted SSA values (forbids gathers, floats, and `div`/`sqrt`).
    pub secret_values: FastHashSet<ValueId>,
    /// Maximum connected SLP tree depth (`<= MAX_SLP_TREE_DEPTH`).
    pub max_tree_depth: usize,
    /// Minimum strictly positive net cost savings (`scalar - total_vec >= margin`).
    pub min_profit_margin: i32,
}

impl SlpConfig {
    /// Builds a strict-IEEE configuration for `target` with default profitability floor (`1`).
    #[must_use]
    pub fn for_target(target: SimdTargetSpec) -> Self {
        Self {
            target,
            is_cryptosafe: target.is_cryptosafe_target,
            secret_values: FastHashSet::default(),
            max_tree_depth: MAX_SLP_TREE_DEPTH,
            min_profit_margin: 1,
        }
    }
}

/// Hardware cost breakdown for one SLP pack or connected tree.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SlpCostBreakdown {
    /// Equivalent scalar execution cost (`lanes * scalar_unit_cost`).
    pub scalar_cost: u32,
    /// Vector instruction execution cost.
    pub vector_cost: u32,
    /// Operand vector-assembly (`splat`/`insertlane`) cost (`0` for chained packs).
    pub insert_cost: u32,
    /// Lane-extraction (`extractlane`) cost for scalar consumers (`0` if pack-internal).
    pub extract_cost: u32,
    /// Signed net savings (`scalar_cost - (vector_cost + insert_cost + extract_cost)`).
    pub net_savings: i32,
}

impl SlpCostBreakdown {
    /// Computes net savings from component costs.
    #[inline]
    #[must_use]
    pub const fn new(
        scalar_cost: u32,
        vector_cost: u32,
        insert_cost: u32,
        extract_cost: u32,
    ) -> Self {
        let total = vector_cost
            .saturating_add(insert_cost)
            .saturating_add(extract_cost);
        Self {
            scalar_cost,
            vector_cost,
            insert_cost,
            extract_cost,
            net_savings: (scalar_cost as i32) - (total as i32),
        }
    }
}

/// One profitable, strict-IEEE horizontal SIMD pack of `2` or `4` isomorphic scalar nodes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpTreePack {
    /// Deterministic pack index within the module plan.
    pub pack_id: u32,
    /// Owning straight-line RVSDG region.
    pub region: RegionId,
    /// Kahn topological depth within `region` (guarantees zero intra-pack edges).
    pub topo_depth: u32,
    /// Isomorphic operation shared by every lane (zero FMA contraction).
    pub op: SlpOp,
    /// Element carrier type (`F64`, `F32`, `I64`, `I32`).
    pub elem: SimdElemKind,
    /// Horizontal lane count (`2` or `4`).
    pub lanes: u8,
    /// Packed RVSDG nodes in canonical lane order.
    pub nodes: Vec<NodeId>,
    /// Output SSA values corresponding 1-to-1 with `nodes`.
    pub outputs: Vec<ValueId>,
    /// Connected SLP tree identifier within `region`.
    pub tree_group: u32,
    /// Per-pack cost breakdown.
    pub cost: SlpCostBreakdown,
}

/// Complete `O(V + E)` strict-IEEE horizontal SLP plan for a [`ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SlpModulePlan {
    /// Target SIMD specification used for planning.
    pub target: SimdTargetSpec,
    /// Whether any `@cryptosafe` guard was active.
    pub has_cryptosafe: bool,
    /// Profitable horizontal SIMD packs in deterministic order.
    pub packs: Vec<SlpTreePack>,
    /// Total scalar nodes packed into SIMD vector ops.
    pub packed_nodes: usize,
    /// Candidate nodes left scalar for any reason.
    pub skipped_nodes: usize,
    /// Candidate packs rejected by the profitability cost model.
    pub rejected_unprofitable: usize,
    /// Candidate `i64` nodes rejected for lacking static `elide_overflow` proof.
    pub rejected_overflow: usize,
    /// Candidate nodes rejected by `@cryptosafe` or `#secret` guards.
    pub rejected_cryptosafe: usize,
    /// Canonical framed BLAKE3 digest over the full plan.
    pub plan_digest: [u8; 32],
}

/// Runs the strictly iterative `O(V + E)` Strict-IEEE Horizontal SLP planner across `module`.
pub fn plan_strict_ieee_slp(
    module: &ZirModule,
    cfg: &SlpConfig,
) -> Result<SlpModulePlan, VecError> {
    validate_module(module)?;
    let mut non_affine: FastHashSet<NodeId> = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine.insert(r.node);
        }
    }
    let crypto_regions = collect_cryptosafe_regions(module);
    let global_crypto = cfg.is_cryptosafe || cfg.target.is_cryptosafe_target;
    let has_cryptosafe = global_crypto || !crypto_regions.is_empty();

    let mut acc = PlanAcc::default();
    for (rid, _) in module.regions.iter_enumerated() {
        let reg_crypto = global_crypto || crypto_regions.contains(&rid);
        plan_region_slp(module, rid, cfg, reg_crypto, &non_affine, &mut acc);
    }

    let mut h = Hasher::with_domain(SLP_VEC_PLAN_DOMAIN);
    h.write_bytes(&[cfg.target.isa.tag(), u8::from(has_cryptosafe)]);
    h.write_u32(u32::from(cfg.target.vector_bits));
    h.write_u64(acc.packs.len() as u64);
    for p in &acc.packs {
        h.write_u32(p.region.0);
        h.write_u32(p.topo_depth);
        h.write_bytes(&[p.op.tag(), p.elem.tag(), p.lanes]);
        for &nid in &p.nodes {
            h.write_u32(nid.0);
        }
    }
    h.write_u64(acc.skipped_nodes as u64);

    Ok(SlpModulePlan {
        target: cfg.target,
        has_cryptosafe,
        packs: acc.packs,
        packed_nodes: acc.packed_nodes,
        skipped_nodes: acc.skipped_nodes,
        rejected_unprofitable: acc.rejected_unprofitable,
        rejected_overflow: acc.rejected_overflow,
        rejected_cryptosafe: acc.rejected_cryptosafe,
        plan_digest: *h.finish().as_bytes(),
    })
}

fn collect_cryptosafe_regions(module: &ZirModule) -> FastHashSet<RegionId> {
    let mut out = FastHashSet::default();
    let mut stack = Vec::new();
    for &fid in &module.cryptosafe_funcs {
        if let Some(fdef) = module.funcs.get(fid) {
            stack.push(fdef.body);
        }
    }
    while let Some(rid) = stack.pop() {
        if out.insert(rid)
            && let Some(reg) = module.regions.get(rid)
        {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    push_child_regions(module, node.kind, &mut stack);
                }
            }
        }
    }
    out
}

pub(crate) fn push_child_regions(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => out.push(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(d) = default_arm {
                out.push(d);
            }
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Apply { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => {}
    }
}

fn exact_i64_bounds(dom: &DomainSummary) -> Option<(Int, Int)> {
    if dom.is_bottom {
        return None;
    }
    let (lo_lim, hi_lim) = (Int::from(i64::MIN), Int::from(i64::MAX));
    if let Some(iv) = &dom.interval
        && let (Some(lo), Some(hi)) = (&iv.lo, &iv.hi)
        && lo <= hi
        && *lo >= lo_lim
        && *hi <= hi_lim
    {
        return Some((lo.clone(), hi.clone()));
    }
    if let Some(c) = &dom.congruence
        && c.modulus.is_zero()
        && c.rem >= lo_lim
        && c.rem <= hi_lim
    {
        return Some((c.rem.clone(), c.rem.clone()));
    }
    if let Some(vals) = &dom.finite_set
        && let (Some(lo), Some(hi)) = (vals.iter().min(), vals.iter().max())
        && *lo >= lo_lim
        && *hi <= hi_lim
    {
        return Some((lo.clone(), hi.clone()));
    }
    None
}

fn i64_bounds_of(module: &ZirModule, vid: ValueId) -> Option<(Int, Int)> {
    module
        .edge_fact(vid)
        .and_then(|f| f.domain.as_ref())
        .and_then(exact_i64_bounds)
}

pub(super) fn i64_proved_no_overflow(
    module: &ZirModule,
    nid: NodeId,
    op: SlpOp,
    out: &EdgeFact,
) -> bool {
    if out.domain.as_ref().and_then(exact_i64_bounds).is_none() {
        return false;
    }
    let (lo_lim, hi_lim) = (Int::from(i64::MIN), Int::from(i64::MAX));
    let bin = |a, b, f: fn(&Int, &Int, &Int, &Int, &Int, &Int) -> bool| {
        i64_bounds_of(module, a)
            .zip(i64_bounds_of(module, b))
            .is_some_and(|((al, ah), (bl, bh))| f(&al, &ah, &bl, &bh, &lo_lim, &hi_lim))
    };
    match (op, module.node_inputs(nid).unwrap_or(&[])) {
        (SlpOp::Neg | SlpOp::Abs, [a]) => {
            i64_bounds_of(module, *a).is_some_and(|(lo, _)| lo > lo_lim)
        }
        (SlpOp::Add, [a, b]) => bin(*a, *b, |al, ah, bl, bh, lo, hi| {
            al.add(bl) >= *lo && ah.add(bh) <= *hi
        }),
        (SlpOp::Sub, [a, b]) => bin(*a, *b, |al, ah, bl, bh, lo, hi| {
            al.sub(bh) >= *lo && ah.sub(bl) <= *hi
        }),
        (SlpOp::Mul, [a, b]) => bin(*a, *b, |al, ah, bl, bh, lo, hi| {
            [al.mul(bl), al.mul(bh), ah.mul(bl), ah.mul(bh)]
                .iter()
                .all(|c| c >= lo && c <= hi)
        }),
        (SlpOp::BitAnd | SlpOp::BitOr | SlpOp::BitXor, [a, b]) => {
            i64_bounds_of(module, *a).is_some() && i64_bounds_of(module, *b).is_some()
        }
        _ => false,
    }
}

#[cfg(test)]
#[path = "slp_vec_tests.rs"]
mod tests;

#[cfg(test)]
mod iso_mem_tests;
