//! Strictly `O(|body|)` iterative α-invariant local region hasher for computing
//! post-fold [`CanonicalSpecHash`] values inside [`crate::mix::spec_call`]
//! without scanning unfinished outer functions in the builder module.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{hash_const, hash_edge_fact, hash_prim_op, hash_region_kind};
use zed_zir::{
    AliasClass, ApplyTarget, FuncId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule,
};

use crate::spec_dedup::{CanonicalSpecHash, DOM_SPEC_RESIDUAL};

/// Computes a deterministic α-invariant post-fold [`CanonicalSpecHash`] for a
/// single specialized function body in strict `O(|body|)` time.
#[must_use]
pub(crate) fn hash_specialized_body(
    module: &ZirModule,
    self_fid: FuncId,
    body: RegionId,
    bta_digest: Digest,
    surviving_params: &[usize],
    interner: &Interner,
) -> CanonicalSpecHash {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_SPEC_RESIDUAL);
    h.write_digest(bta_digest);
    h.write_u64(surviving_params.len() as u64);
    for &p in surviving_params {
        h.write_u64(p as u64);
    }

    let empty_depths: DenseMap<RegionId, u32> = DenseMap::new();
    let mut val_ord: FastHashMap<ValueId, u32> = FastHashMap::default();
    let mut next_ord = 0u32;
    let mut rstack = vec![body];
    while let Some(rid) = rstack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        hash_region_kind(&mut h, reg.kind);
        h.write_u64(reg.params.len() as u64);
        for &p in &reg.params {
            let ord = next_ord;
            next_ord = next_ord.saturating_add(1);
            val_ord.insert(p, ord);
            hash_val_fact(&mut h, module, p, interner, &empty_depths);
        }
        h.write_u64(reg.nodes.len() as u64);
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            hash_node_kind(
                &mut h,
                module,
                self_fid,
                nid,
                node.kind,
                interner,
                &mut rstack,
            );
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            h.write_u64(ins.len() as u64);
            for &iv in ins {
                write_val_ref(&mut h, &val_ord, iv);
            }
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            h.write_u64(outs.len() as u64);
            for &ov in outs {
                let ord = next_ord;
                next_ord = next_ord.saturating_add(1);
                val_ord.insert(ov, ord);
                hash_val_fact(&mut h, module, ov, interner, &empty_depths);
            }
        }
        h.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            write_val_ref(&mut h, &val_ord, rv);
            hash_val_fact(&mut h, module, rv, interner, &empty_depths);
        }
    }
    CanonicalSpecHash(h.finish())
}

fn write_val_ref(h: &mut Hasher, val_ord: &FastHashMap<ValueId, u32>, vid: ValueId) {
    match val_ord.get(&vid).copied() {
        Some(ord) => {
            h.write_tag(1);
            h.write_u32(ord);
        }
        None => {
            h.write_tag(0);
            h.write_u32(vid.0);
        }
    }
}

fn hash_val_fact(
    h: &mut Hasher,
    module: &ZirModule,
    vid: ValueId,
    interner: &Interner,
    empty_depths: &DenseMap<RegionId, u32>,
) {
    if let Some(ef) = module.edge_fact(vid) {
        h.write_tag(1);
        let mut norm = ef.clone();
        norm.alias = AliasClass::Unknown;
        hash_edge_fact(h, &norm, interner, empty_depths);
    } else {
        h.write_tag(0);
    }
}

fn hash_node_kind(
    h: &mut Hasher,
    module: &ZirModule,
    self_fid: FuncId,
    nid: zed_zir::NodeId,
    kind: NodeKind,
    interner: &Interner,
    rstack: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Const(cid) => {
            h.write_tag(1);
            if let Some(cv) = module.const_val(cid) {
                hash_const(h, cv, interner);
            }
        }
        NodeKind::Prim(op) => {
            h.write_tag(2);
            hash_prim_op(h, op, interner);
        }
        NodeKind::LoadParam { index } => {
            h.write_tag(3);
            h.write_u32(index);
        }
        NodeKind::Return => h.write_tag(4),
        NodeKind::Apply { target } => hash_apply_node(h, module, self_fid, target, interner),
        NodeKind::Gamma { branches } => {
            h.write_tag(6);
            push_rev_regions(h, module.gamma_branches(branches).unwrap_or(&[]), rstack);
        }
        NodeKind::Theta { body } => {
            h.write_tag(7);
            rstack.push(body);
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            h.write_tag(8);
            h.write_u32(param_count);
            h.write_u32(result_count);
            rstack.push(body);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => hash_else_handle(h, module, body, arms, default_arm, interner, rstack),
        NodeKind::PortCall { port, op } => {
            h.write_tag(10);
            h.write_str(interner.resolve(port).unwrap_or(""));
            h.write_tag(op as u8);
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            h.write_tag(11);
            h.write_tag(op.to_tag());
            h.write_bool(full_scan);
            push_rev_regions(h, module.par_bool_branches(branches).unwrap_or(&[]), rstack);
        }
        NodeKind::ParFork {
            join_mode: jm,
            fork_mode: fm,
            spec_arm_mask: sm,
            branches: br,
        } => hash_par_fork_node(h, module, nid, (jm, fm, sm, br), rstack),
        NodeKind::DagSchedule {
            fork_mode: fm,
            chunks: ch,
            schedule_idx: si,
        } => hash_dag_schedule_node(h, module, (fm, ch, si), rstack),
    }
}

fn hash_apply_node(
    h: &mut Hasher,
    module: &ZirModule,
    self_fid: FuncId,
    target: ApplyTarget,
    interner: &Interner,
) {
    h.write_tag(5);
    match target {
        ApplyTarget::Direct(f) if f == self_fid => h.write_tag(1),
        ApplyTarget::Direct(f) => {
            h.write_tag(2);
            hash_callee_identity(h, module, f, interner);
        }
        ApplyTarget::Indirect => h.write_tag(3),
    }
}

fn hash_par_fork_node(
    h: &mut Hasher,
    module: &ZirModule,
    nid: zed_zir::NodeId,
    meta: (zed_zir::JoinMode, zed_zir::ForkMode, u32, zed_zir::IdSpan),
    rstack: &mut Vec<RegionId>,
) {
    let (join_mode, fork_mode, spec_arm_mask, branches) = meta;
    h.write_tag(12);
    h.write_tag(join_mode as u8);
    h.write_tag(fork_mode as u8);
    h.write_u32(spec_arm_mask);
    if let Some(plan) = module.par_fork_plan_for(nid) {
        h.write_bool(plan.cryptosafe);
        h.write_u8(plan.spec_mem_headroom_pct);
        h.write_bool(plan.guard.is_some());
        h.write_u64(plan.branch_quanta.len() as u64);
        for q in &plan.branch_quanta {
            h.write_u64((u64::from(q.work_lb_us) << 32) | u64::from(q.work_ub_us));
            h.write_u32(q.depth_ub_us);
            h.write_u64(q.alloc_bytes_ub);
            h.write_bool(q.super_constant);
        }
    }
    push_rev_regions(h, module.par_fork_branches(branches).unwrap_or(&[]), rstack);
}

fn hash_dag_schedule_node(
    h: &mut Hasher,
    module: &ZirModule,
    meta: (zed_zir::ForkMode, zed_zir::IdSpan, u32),
    rstack: &mut Vec<RegionId>,
) {
    let (fork_mode, chunks, schedule_idx) = meta;
    h.write_tag(13);
    h.write_tag(fork_mode as u8);
    if let Some(plan) = module.dag_schedules.get(schedule_idx as usize) {
        h.write_u64(plan.edges.len() as u64);
        for e in &plan.edges {
            h.write_u64((u64::from(e.from_chunk) << 32) | u64::from(e.to_chunk));
        }
        h.write_u64(plan.output_sources.len() as u64);
        for &(c, r) in &plan.output_sources {
            h.write_u64((u64::from(c) << 32) | u64::from(r));
        }
    }
    push_rev_regions(h, module.dag_schedule_chunks(chunks).unwrap_or(&[]), rstack);
}

fn push_rev_regions(h: &mut Hasher, regions: &[RegionId], rstack: &mut Vec<RegionId>) {
    h.write_u64(regions.len() as u64);
    for &r in regions.iter().rev() {
        rstack.push(r);
    }
}

fn hash_else_handle(
    h: &mut Hasher,
    module: &ZirModule,
    body: RegionId,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    interner: &Interner,
    rstack: &mut Vec<RegionId>,
) {
    h.write_tag(9);
    match default_arm {
        Some(d) => {
            h.write_tag(1);
            rstack.push(d);
        }
        None => h.write_tag(0),
    }
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    h.write_u64(arm_slice.len() as u64);
    for a in arm_slice.iter().rev() {
        h.write_str(interner.resolve(a.atom).unwrap_or(""));
        rstack.push(a.handler);
    }
    rstack.push(body);
}

/// Extracts a pure constant return value if `body` collapsed to a single pure
/// `Const` result with no calls, loops, branches, or port operations.
#[must_use]
pub(crate) fn extract_pure_const_body(
    module: &ZirModule,
    body: RegionId,
) -> Option<zed_zir::ConstVal> {
    let reg = module.regions.get(body)?;
    if reg.results.len() != 1 {
        return None;
    }
    let vdef = module.values.get(reg.results[0])?;
    let zed_zir::ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    let NodeKind::Const(cid) = module.nodes.get(node)?.kind else {
        return None;
    };
    for &nid in &reg.nodes {
        if !is_pure_non_trapping_const_body_node(module, nid) {
            return None;
        }
    }
    module.const_val(cid).cloned()
}

fn hash_callee_identity(h: &mut Hasher, module: &ZirModule, fid: FuncId, interner: &Interner) {
    let Some(fdef) = module.funcs.get(fid) else {
        h.write_tag(0);
        h.write_u32(fid.0);
        return;
    };
    h.write_tag(1);
    h.write_u32(fid.0);
    h.write_str(interner.resolve(fdef.name).unwrap_or(""));
    h.write_bool(fdef.exported);
    if let Some(reg) = module.regions.get(fdef.body) {
        let empty_depths: DenseMap<RegionId, u32> = DenseMap::new();
        h.write_u64(reg.params.len() as u64);
        for &pv in &reg.params {
            hash_val_fact(h, module, pv, interner, &empty_depths);
        }
        h.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            hash_val_fact(h, module, rv, interner, &empty_depths);
        }
    }
}

fn is_pure_non_trapping_const_body_node(module: &ZirModule, nid: zed_zir::NodeId) -> bool {
    let Some(nd) = module.nodes.get(nid) else {
        return false;
    };
    let all_pure = module.node_outputs(nid).unwrap_or(&[]).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    });
    if !all_pure {
        return false;
    }
    match nd.kind {
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => true,
        NodeKind::Prim(op) => {
            use PrimOp as P;
            matches!(op, P::Add | P::Sub | P::Mul | P::Neg | P::Abs)
                || matches!(op, P::And | P::Or | P::Not | P::Xor)
                || matches!(op, P::BitAnd | P::BitOr | P::BitXor | P::BitNot)
                || matches!(op, P::Eq | P::Ne | P::Lt | P::Le | P::Gt | P::Ge)
                || matches!(op, P::IsAnyAtom | P::AtomIs(_) | P::AtomTag)
                || matches!(op, P::TupleMake | P::ArrayMake | P::RecordMake)
                || matches!(op, P::BytesLen | P::BytesConcat | P::StrLen | P::StrByteLen)
                || matches!(op, P::StrBytes | P::StrSlice)
                || crate::mix::eval_cast_const::is_pure_non_trapping_cast_or_str_op(op)
        }
        _ => false,
    }
}

/// Partitions callee parameters into surviving dynamic `ParamSpec`s, surviving
/// original indices, per-slot remapping, and static constant bindings.
#[must_use]
#[expect(
    clippy::type_complexity,
    reason = "parameter projection returns surviving specs, original indices, remap table, and static bindings"
)]
pub(crate) fn project_spec_params(
    src: &ZirModule,
    old_params: &[ValueId],
    args: &[crate::spec::SpecArg],
) -> (
    Vec<zed_zir::ParamSpec>,
    Vec<usize>,
    Vec<Option<u32>>,
    Vec<(ValueId, zed_zir::ConstVal)>,
) {
    let mut specs = Vec::new();
    let mut surviving = Vec::new();
    let mut remap = Vec::with_capacity(old_params.len());
    let mut static_binds = Vec::new();
    for (idx, &pvid) in old_params.iter().enumerate() {
        if let Some(crate::spec::SpecArg::Const(c)) = args.get(idx) {
            remap.push(None);
            static_binds.push((pvid, c.clone()));
        } else {
            let slot = u32::try_from(specs.len()).unwrap_or(u32::MAX);
            remap.push(Some(slot));
            surviving.push(idx);
            specs.push(zed_zir::ParamSpec {
                name: src.values.get(pvid).and_then(|d| d.name),
                fact: src.edge_fact(pvid).cloned().unwrap_or_default(),
            });
        }
    }
    (specs, surviving, remap, static_binds)
}

#[cfg(test)]
mod par_fork_hash_tests {
    use super::*;
    use zed_span::Span;
    use zed_zir::{
        DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ForkMode,
        JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, RegionKind, WorkQuantum, ZirType,
    };

    #[test]
    fn local_hash_covers_par_fork_and_dag_schedule() -> Result<(), Box<dyn std::error::Error>> {
        let (mut int, mut b) = (Interner::new(), ModuleBuilder::new());
        let (sp, ef) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let ps = [ParamSpec::typed(None, ZirType::Int)];
        let (fid, body, p) = b.begin_function(int.intern("f"), &ps, true, sp)?;
        let ((b0, p0), (b1, p1)) = (
            b.create_region(RegionKind::ParForkBranch, &ps)?,
            b.create_region(RegionKind::ParForkBranch, &ps)?,
        );
        b.set_region_results(b0, &p0)?;
        b.set_region_results(b1, &p1)?;
        let pf_spec = ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &p,
            branches: &[b0, b1],
            branch_quanta: vec![WorkQuantum::constant(40, 50, 0); 2],
            out_facts: &[ef.clone(), ef.clone()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        };
        let (_, pf) = b.emit_par_fork(body, pf_spec, sp)?;
        let ((c0, cp0), (c1, cp1)) = (
            b.create_region(RegionKind::DagChunk, &ps)?,
            b.create_region(RegionKind::DagChunk, &ps)?,
        );
        b.set_region_results(c0, &cp0)?;
        b.set_region_results(c1, &cp1)?;
        let mk = |region, heft_rank, src| DagChunkMeta {
            region,
            quantum: WorkQuantum::constant(40, 50, 0),
            heft_rank,
            lpt_rank: 40,
            heft_lane: 0,
            input_sources: vec![src],
            result_count: 1,
        };
        let c1_src = DagInputSource::ChunkOutput {
            chunk: 0,
            result_idx: 0,
        };
        let ds_spec = DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pf[0]],
            chunks: vec![
                mk(c0, 90, DagInputSource::OuterInput(0)),
                mk(c1, 40, c1_src),
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: &[ef],
        };
        let (_, ds) = b.emit_dag_schedule(body, ds_spec, sp)?;
        b.set_region_results(body, &ds)?;
        let m = b.finish();
        assert_eq!(
            hash_specialized_body(&m, fid, body, Digest::ZERO, &[0], &int),
            hash_specialized_body(&m, fid, body, Digest::ZERO, &[0], &int)
        );
        assert!(extract_pure_const_body(&m, RegionId(99)).is_none());
        let (mut h99, mut h100) = (Hasher::new(Domain::Zir), Hasher::new(Domain::Zir));
        hash_callee_identity(&mut h99, &m, FuncId(99), &int);
        hash_callee_identity(&mut h100, &m, FuncId(100), &int);
        assert_ne!(h99.finish(), h100.finish());
        assert!(!is_pure_non_trapping_const_body_node(
            &m,
            zed_zir::NodeId(999)
        ));
        Ok(())
    }
}
