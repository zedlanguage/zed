//! Strictly `O(|body|)` iterative α-invariant local region hasher for computing
//! post-fold [`CanonicalSpecHash`] values inside [`crate::mix::spec_call`]
//! without scanning unfinished outer functions in the builder module.

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{hash_const, hash_prim_op, hash_region_kind, hash_type};
use zed_zir::{ApplyTarget, FuncId, NodeKind, PrimOp, Purity, RegionId, ValueId, ZirModule};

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
        }
        h.write_u64(reg.nodes.len() as u64);
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            hash_node_kind(&mut h, module, self_fid, node.kind, interner, &mut rstack);
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            h.write_u64(ins.len() as u64);
            for &iv in ins {
                match val_ord.get(&iv).copied() {
                    Some(ord) => {
                        h.write_tag(1);
                        h.write_u32(ord);
                    }
                    None => h.write_tag(0),
                }
            }
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            h.write_u64(outs.len() as u64);
            for &ov in outs {
                let ord = next_ord;
                next_ord = next_ord.saturating_add(1);
                val_ord.insert(ov, ord);
            }
        }
        h.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            match val_ord.get(&rv).copied() {
                Some(ord) => {
                    h.write_tag(1);
                    h.write_u32(ord);
                }
                None => h.write_tag(0),
            }
        }
    }
    CanonicalSpecHash(h.finish())
}

fn hash_node_kind(
    h: &mut Hasher,
    module: &ZirModule,
    self_fid: FuncId,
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
        NodeKind::Apply { target } => {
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
        NodeKind::Gamma { branches } => {
            h.write_tag(6);
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            h.write_u64(brs.len() as u64);
            for &b in brs.iter().rev() {
                rstack.push(b);
            }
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
        } => hash_par_bool(h, module, op, full_scan, branches, rstack),
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            hash_par_fork_or_dag(h, module, kind, rstack);
        }
    }
}

fn hash_par_fork_or_dag(
    h: &mut Hasher,
    module: &ZirModule,
    kind: NodeKind,
    rstack: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => {
            h.write_tag(12);
            h.write_tag(join_mode as u8);
            h.write_tag(fork_mode as u8);
            h.write_u32(spec_arm_mask);
            let brs = module.par_fork_branches(branches).unwrap_or(&[]);
            h.write_u64(brs.len() as u64);
            for &b in brs.iter().rev() {
                rstack.push(b);
            }
        }
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => {
            h.write_tag(13);
            h.write_tag(fork_mode as u8);
            h.write_u32(schedule_idx);
            let chs = module.dag_schedule_chunks(chunks).unwrap_or(&[]);
            h.write_u64(chs.len() as u64);
            for &c in chs.iter().rev() {
                rstack.push(c);
            }
        }
        _ => {}
    }
}

fn hash_par_bool(
    h: &mut Hasher,
    module: &ZirModule,
    op: zed_zir::ParBoolOp,
    full_scan: bool,
    branches: zed_zir::IdSpan,
    rstack: &mut Vec<RegionId>,
) {
    h.write_tag(11);
    h.write_tag(op.to_tag());
    h.write_bool(full_scan);
    let brs = module.par_bool_branches(branches).unwrap_or(&[]);
    h.write_u64(brs.len() as u64);
    for &b in brs.iter().rev() {
        rstack.push(b);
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
        return;
    };
    h.write_tag(1);
    h.write_str(interner.resolve(fdef.name).unwrap_or(""));
    h.write_bool(fdef.exported);
    if let Some(reg) = module.regions.get(fdef.body) {
        h.write_u64(reg.params.len() as u64);
        for &pv in &reg.params {
            if let Some(ef) = module.edge_fact(pv) {
                hash_type(h, &ef.ty, interner);
            }
        }
        h.write_u64(reg.results.len() as u64);
        for &rv in &reg.results {
            if let Some(ef) = module.edge_fact(rv) {
                hash_type(h, &ef.ty, interner);
            }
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
        NodeKind::Prim(op) => matches!(
            op,
            PrimOp::Add
                | PrimOp::Sub
                | PrimOp::Mul
                | PrimOp::Neg
                | PrimOp::Abs
                | PrimOp::And
                | PrimOp::Or
                | PrimOp::Not
                | PrimOp::Xor
                | PrimOp::BitAnd
                | PrimOp::BitOr
                | PrimOp::BitXor
                | PrimOp::BitNot
                | PrimOp::Eq
                | PrimOp::Ne
                | PrimOp::Lt
                | PrimOp::Le
                | PrimOp::Gt
                | PrimOp::Ge
                | PrimOp::IsAnyAtom
                | PrimOp::AtomIs(_)
                | PrimOp::AtomTag
                | PrimOp::TupleMake
                | PrimOp::ArrayMake
                | PrimOp::RecordMake
                | PrimOp::BytesLen
                | PrimOp::BytesConcat
        ),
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
    fn local_hash_covers_par_fork_and_dag_schedule() {
        let mut int = Interner::new();
        let mut b = ModuleBuilder::new();
        let (sp, ef) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let ps = [ParamSpec::typed(None, ZirType::Int)];
        let (fid, body, p) = b.begin_function(int.intern("f"), &ps, true, sp).expect("f");
        let (b0, p0) = b.create_region(RegionKind::ParForkBranch, &ps).expect("b0");
        let (b1, p1) = b.create_region(RegionKind::ParForkBranch, &ps).expect("b1");
        let _ = (b.set_region_results(b0, &p0), b.set_region_results(b1, &p1));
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
        let (_, pf) = b.emit_par_fork(body, pf_spec, sp).expect("pf");
        let (c0, cp0) = b.create_region(RegionKind::DagChunk, &ps).expect("c0");
        let (c1, cp1) = b.create_region(RegionKind::DagChunk, &ps).expect("c1");
        let _ = (
            b.set_region_results(c0, &cp0),
            b.set_region_results(c1, &cp1),
        );
        let mk = |region, heft_rank, src| DagChunkMeta {
            region,
            quantum: WorkQuantum::constant(40, 50, 0),
            heft_rank,
            lpt_rank: 40,
            heft_lane: 0,
            input_sources: vec![src],
            result_count: 1,
        };
        let ds_spec = DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[pf[0]],
            chunks: vec![
                mk(c0, 90, DagInputSource::OuterInput(0)),
                mk(
                    c1,
                    40,
                    DagInputSource::ChunkOutput {
                        chunk: 0,
                        result_idx: 0,
                    },
                ),
            ],
            edges: vec![DagChunkEdge {
                from_chunk: 0,
                to_chunk: 1,
            }],
            output_sources: vec![(1, 0)],
            out_facts: &[ef],
        };
        let (_, ds) = b.emit_dag_schedule(body, ds_spec, sp).expect("ds");
        b.set_region_results(body, &ds).expect("body");
        let m = b.finish();
        let h1 = hash_specialized_body(&m, fid, body, Digest::ZERO, &[0], &int);
        assert_eq!(
            h1,
            hash_specialized_body(&m, fid, body, Digest::ZERO, &[0], &int)
        );
    }
}
