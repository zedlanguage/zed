//! Flat-arena RVSDG ZIR rewrite primitives, clamped slice-bound emission,
//! guarded `#outOfBounds` projection emission, dead-node pruning, and
//! framed `Domain::Cert` certificate hashing for UMP-8A.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FramedHasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirError, ZirModule, ZirType, compact_module_funcs, validate_module,
};

use super::analysis::{UseDefIndex, child_regions, classify_carrier_op};
use super::{CarrierFuseCert, CarrierKind, ElidedCarrierPlan};

/// Sticky-error wrapper around [`ModuleBuilder`] so emission helpers remain
/// concise and panic-free while preserving fail-closed [`ZirError`] reporting.
pub(super) struct ZirEmit {
    b: ModuleBuilder,
    err: Option<ZirError>,
}

impl ZirEmit {
    pub(super) fn from_module(module: &mut ZirModule) -> Self {
        Self {
            b: ModuleBuilder::from_existing(std::mem::take(module)),
            err: None,
        }
    }

    fn take<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                self.err.get_or_insert(e);
                fallback
            }
        }
    }

    pub(super) fn c_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.b.emit_const(region, val, fact, span).map(|(_, v)| v);
        self.take(res, ValueId::from_u32(0))
    }

    pub(super) fn prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        ins: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self
            .b
            .emit_prim(region, op, ins, fact, span)
            .map(|(_, v)| v);
        self.take(res, ValueId::from_u32(0))
    }

    pub(super) fn region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, params);
        self.take(res, (RegionId::from_u32(0), Vec::new()))
    }

    pub(super) fn set_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(region, results);
        self.take(res, ());
    }

    pub(super) fn gamma_multi(
        &mut self,
        region: RegionId,
        pred: ValueId,
        ins: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .b
            .emit_gamma(region, pred, ins, branches, out_facts, span)
            .map(|(_, vs)| vs);
        self.take(res, Vec::new())
    }

    pub(super) fn gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        ins: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> ValueId {
        self.gamma_multi(region, pred, ins, branches, out_facts, span)
            .first()
            .copied()
            .unwrap_or_else(|| ValueId::from_u32(0))
    }

    pub(super) fn theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        ins: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .b
            .emit_theta(region, body, ins, out_facts, span)
            .map(|(_, vs)| vs);
        self.take(res, Vec::new())
    }

    pub(super) fn finish_into(self, module: &mut ZirModule) -> Result<(), ZirError> {
        *module = self.b.finish();
        if let Some(e) = self.err {
            return Err(e);
        }
        Ok(())
    }
}

/// Computes the canonical framed `Domain::Cert` BLAKE3 digest for a [`CarrierFuseCert`].
pub(super) fn compute_cert_digest(
    func: FuncId,
    carrier: CarrierKind,
    plan: ElidedCarrierPlan,
    non_escape_verified: bool,
    utf8_boundary_preserved: bool,
    bounds_trap_preserved: bool,
) -> Digest {
    let mut h = FramedHasher::new(Domain::Cert);
    h.write_bytes(b"ump8a.carrier_fuse.v1");
    h.write_u32(func.to_u32());
    h.write_u8(carrier.tag());
    match plan {
        ElidedCarrierPlan::FusedStream {
            carrier: pc,
            producer_theta,
            consumer_theta,
        } => {
            h.write_u8(1);
            h.write_u8(pc.tag());
            h.write_u32(producer_theta.to_u32());
            h.write_u32(consumer_theta.to_u32());
        }
        ElidedCarrierPlan::AlgebraicDeforest {
            carrier: pc,
            law,
            root_node,
        } => {
            h.write_u8(2);
            h.write_u8(pc.tag());
            h.write_u8(law.tag());
            h.write_u32(root_node.to_u32());
        }
    }
    h.write_bool(non_escape_verified);
    h.write_bool(utf8_boundary_preserved);
    h.write_bool(bounds_trap_preserved);
    h.finish()
}

/// Builds a framed [`CarrierFuseCert`] with all safety flags recorded.
pub(super) fn make_cert(
    func: FuncId,
    carrier: CarrierKind,
    plan: ElidedCarrierPlan,
) -> CarrierFuseCert {
    let digest = compute_cert_digest(func, carrier, plan, true, true, true);
    CarrierFuseCert {
        func,
        carrier,
        plan,
        non_escape_verified: true,
        utf8_boundary_preserved: true,
        bounds_trap_preserved: true,
        digest,
    }
}

/// Moves newly appended nodes `region.nodes[prev_len..]` right before `anchor`
/// so topological SSA dominance is strictly preserved.
pub(super) fn splice_tail_before(
    module: &mut ZirModule,
    region: RegionId,
    anchor: NodeId,
    prev_len: usize,
) {
    if let Some(reg) = module.regions.get_mut(region)
        && prev_len < reg.nodes.len()
        && let Some(pos) = reg.nodes[..prev_len].iter().position(|&n| n == anchor)
    {
        let tail: Vec<NodeId> = reg.nodes.drain(prev_len..).collect();
        reg.nodes.splice(pos..pos, tail);
    }
}

/// Replaces every reference to `from` with `to` inside `root_region` and its children.
pub(super) fn replace_value_in_tree(
    module: &mut ZirModule,
    root_region: RegionId,
    from: ValueId,
    to: ValueId,
) {
    let mut stack = vec![root_region];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get_mut(rid) {
            for res in &mut reg.results {
                if *res == from {
                    *res = to;
                }
            }
        }
        let nodes = module
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            if let Some(node) = module.nodes.get(nid)
                && let Some(range) = node.inputs.checked_range(module.value_pool.len())
            {
                for v in &mut module.value_pool[range] {
                    if *v == from {
                        *v = to;
                    }
                }
            }
            stack.extend(child_regions(module, nid));
        }
    }
}

/// Emits `select(lhs < rhs, when_true, when_false)` where `when_true` is `rhs`
/// for `max` (`pick_max = true`) or `lhs` for `min` (`pick_max = false`).
pub(super) fn emit_minmax_int(
    e: &mut ZirEmit,
    region: RegionId,
    lhs: ValueId,
    rhs: ValueId,
    pick_max: bool,
    span: Span,
) -> ValueId {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let lt = e.prim(region, PrimOp::Lt, &[lhs, rhs], fb, span);
    let params = [ParamSpec::new(fi.clone()), ParamSpec::new(fi.clone())];
    let (br_f, pf) = e.region(RegionKind::GammaBranch, &params);
    let (br_t, pt) = e.region(RegionKind::GammaBranch, &params);
    let (f_idx, t_idx) = if pick_max { (0, 1) } else { (1, 0) };
    e.set_results(br_f, &[pf[f_idx]]);
    e.set_results(br_t, &[pt[t_idx]]);
    e.gamma(region, lt, &[lhs, rhs], &[br_f, br_t], &[fi], span)
}

/// Emits exact dynamic clamped bounds `(new_lo, new_hi)` for
/// `Slice(Slice(x, a, b), c, d)`.
pub(super) fn emit_clamped_nested_bounds(
    e: &mut ZirEmit,
    region: RegionId,
    bounds: [ValueId; 4],
    span: Span,
) -> (ValueId, ValueId) {
    let fi = EdgeFact::typed(ZirType::Int);
    let zero = e.c_const(region, ConstVal::Int(Int::from(0)), fi.clone(), span);
    let lo1 = emit_minmax_int(e, region, bounds[0], zero, true, span);
    let hi1 = emit_minmax_int(e, region, bounds[1], lo1, true, span);
    let c1 = emit_minmax_int(e, region, bounds[2], zero, true, span);
    let d1 = emit_minmax_int(e, region, bounds[3], c1, true, span);
    let sum_lo = e.prim(region, PrimOp::Add, &[lo1, c1], fi.clone(), span);
    let sum_hi = e.prim(region, PrimOp::Add, &[lo1, d1], fi, span);
    let new_lo = emit_minmax_int(e, region, sum_lo, hi1, false, span);
    let new_hi = emit_minmax_int(e, region, sum_hi, hi1, false, span);
    (new_lo, new_hi)
}

/// Emits a bounds-preserving `Gamma` for `get_op(Slice(base, lo, hi), idx)`.
#[expect(
    clippy::too_many_arguments,
    reason = "guarded slice get needs emitter, base, bounds, idx, op, fact, interner, span"
)]
pub(super) fn emit_guarded_slice_get(
    e: &mut ZirEmit,
    region: RegionId,
    base: ValueId,
    base_fact: EdgeFact,
    lo: ValueId,
    hi: ValueId,
    idx: ValueId,
    get_op: PrimOp,
    out_fact: EdgeFact,
    interner: &mut Interner,
    span: Span,
) -> ValueId {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let zero = e.c_const(region, ConstVal::Int(Int::from(0)), fi.clone(), span);
    let lo1 = emit_minmax_int(e, region, lo, zero, true, span);
    let hi1 = emit_minmax_int(e, region, hi, lo1, true, span);
    let shifted = e.prim(region, PrimOp::Add, &[lo1, idx], fi.clone(), span);
    let ge0 = e.prim(region, PrimOp::Ge, &[idx, zero], fb.clone(), span);
    let lt_hi = e.prim(region, PrimOp::Lt, &[shifted, hi1], fb.clone(), span);
    let in_rng = e.prim(region, PrimOp::And, &[ge0, lt_hi], fb, span);

    let oob_sym = interner.intern("outOfBounds");
    let oob_fact = EdgeFact::typed(ZirType::Atom(Some(oob_sym)));
    let br_params = [ParamSpec::new(base_fact), ParamSpec::new(fi)];

    let (br_f, _) = e.region(RegionKind::GammaBranch, &br_params);
    let oob_v = e.c_const(br_f, ConstVal::Atom(oob_sym), oob_fact, span);
    e.set_results(br_f, &[oob_v]);

    let (br_t, pt) = e.region(RegionKind::GammaBranch, &br_params);
    let got = e.prim(br_t, get_op, &[pt[0], pt[1]], out_fact.clone(), span);
    e.set_results(br_t, &[got]);

    e.gamma(
        region,
        in_rng,
        &[base, shifted],
        &[br_f, br_t],
        &[out_fact],
        span,
    )
}

/// Removes dead pure carrier-related nodes (and dead pure `Theta` producers)
/// in reverse topological order so elided allocations disappear from the region.
pub(super) fn prune_dead_carrier_nodes(module: &mut ZirModule, root_region: RegionId) -> bool {
    let mut any_removed = false;
    loop {
        let idx = UseDefIndex::build(module, root_region);
        if prune_region_pass(module, &idx, root_region) == 0 {
            break;
        }
        any_removed = true;
    }
    any_removed
}

fn prune_region_pass(module: &mut ZirModule, idx: &UseDefIndex, rid: RegionId) -> usize {
    let mut removed = 0;
    let nodes = module
        .regions
        .get(rid)
        .map_or_else(Vec::new, |r| r.nodes.clone());
    let children: Vec<RegionId> = nodes
        .iter()
        .flat_map(|&n| child_regions(module, n))
        .collect();
    for child in children {
        removed += prune_region_pass(module, idx, child);
    }

    let mut keep = Vec::with_capacity(nodes.len());
    for nid in nodes {
        if is_dead_removable(module, idx, nid) {
            removed += 1;
        } else {
            keep.push(nid);
        }
    }
    if let Some(reg) = module.regions.get_mut(rid) {
        reg.nodes = keep;
    }
    removed
}

fn is_dead_removable(module: &ZirModule, idx: &UseDefIndex, nid: NodeId) -> bool {
    let removable = classify_carrier_op(module, nid).is_some()
        || match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Theta { body }) => super::analysis::is_pure_region(module, body),
            Some(NodeKind::Gamma { branches }) => module
                .gamma_branches(branches)
                .unwrap_or(&[])
                .iter()
                .all(|&br| super::analysis::is_pure_region(module, br)),
            Some(NodeKind::Const(_)) => true,
            _ => false,
        };
    removable
        && module.node_outputs(nid).is_some_and(|outs| {
            !outs.is_empty()
                && outs
                    .iter()
                    .all(|&v| !idx.is_region_result(v) && idx.uses_of(v).is_empty())
        })
}

/// Compacts removed arena entries (when `changed`) and re-validates `module`.
pub(super) fn finalize_module(module: &mut ZirModule, changed: bool) -> Result<(), ZirError> {
    if changed {
        compact_module_funcs(module)?;
    }
    validate_module(module)
}
