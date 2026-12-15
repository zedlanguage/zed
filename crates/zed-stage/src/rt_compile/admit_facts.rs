//! Transitive `#secret`/`@cryptosafe` callee auditing and `SpecArg::Const`
//! static `ZirType` + `DomainSummary` refinement validation for
//! [`crate::rt_compile`].

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::hash::{hash_const, hash_edge_fact, hash_prim_op, hash_region_kind};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, FuncId, IdSpan, NodeId, NodeKind, ParBoolOp,
    PortOp, RegionId, ValueId, ValueOrigin, ZirError, ZirModule, ZirType,
    alpha_hash_module_with_funcs,
};

use crate::bta::BtaSeeds;
use crate::residual_topo::push_child_regions;
use crate::rt_compile::admit::{RtCompileError, RtCompileRefusal};
use crate::rt_compile::policy::StaticInput;
use crate::spec::SpecArg;

/// Returns `true` if `root_fid` or any transitively reachable direct callee is
/// marked `@cryptosafe` or touches `#secret` values/parameters.
pub(crate) fn has_transitive_secret_or_cryptosafe(
    pre_spec: &ZirModule,
    root_fid: FuncId,
    seeds: &BtaSeeds,
) -> bool {
    let mut visited = FastHashSet::default();
    let mut fstack = vec![root_fid];
    let mut rstack: Vec<RegionId> = Vec::new();
    let mut kids: Vec<RegionId> = Vec::new();
    while let Some(fid) = fstack.pop() {
        if !visited.insert(fid) {
            continue;
        }
        if seeds.cryptosafe_funcs.contains(&fid) || pre_spec.cryptosafe_funcs.contains(&fid) {
            return true;
        }
        let Some(fdef) = pre_spec.funcs.get(fid) else {
            continue;
        };
        if scan_func_body_for_secrets(
            pre_spec,
            fid,
            fdef.body,
            fid != root_fid,
            seeds,
            &mut fstack,
            &mut rstack,
            &mut kids,
        ) {
            return true;
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative region scan threads module, func id, body, callee flag, seeds, and scratch stacks"
)]
fn scan_func_body_for_secrets(
    pre_spec: &ZirModule,
    fid: FuncId,
    body: RegionId,
    is_callee: bool,
    seeds: &BtaSeeds,
    fstack: &mut Vec<FuncId>,
    rstack: &mut Vec<RegionId>,
    kids: &mut Vec<RegionId>,
) -> bool {
    rstack.clear();
    rstack.push(body);
    while let Some(rid) = rstack.pop() {
        let Some(reg) = pre_spec.regions.get(rid) else {
            continue;
        };
        for (pi, &pv) in reg.params.iter().enumerate() {
            let slot = u32::try_from(pi).unwrap_or(u32::MAX);
            if (is_callee && rid == body && seeds.secret_params.contains(&(fid, slot)))
                || ((is_callee || rid != body) && seeds.secret_values.contains(&pv))
            {
                return true;
            }
        }
        for &nid in &reg.nodes {
            let Some(nd) = pre_spec.nodes.get(nid) else {
                continue;
            };
            if (is_callee || !matches!(nd.kind, NodeKind::LoadParam { .. }))
                && pre_spec
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .any(|v| seeds.secret_values.contains(v))
            {
                return true;
            }
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } = nd.kind
            {
                fstack.push(callee);
            }
            kids.clear();
            push_child_regions(pre_spec, nd.kind, kids);
            rstack.extend(kids.iter().copied());
        }
    }
    false
}

/// Validates every supplied `SpecArg::Const` against the target function
/// parameter's static [`ZirType`] and [`DomainSummary`] refinement bounds.
pub(crate) fn validate_static_arg_facts(
    pre_spec: &ZirModule,
    fid: FuncId,
    static_inputs: &[StaticInput],
) -> Result<(), RtCompileError> {
    let Some(reg) = pre_spec
        .funcs
        .get(fid)
        .and_then(|f| pre_spec.regions.get(f.body))
    else {
        return Ok(());
    };
    for (idx, si) in static_inputs.iter().enumerate() {
        let SpecArg::Const(cv) = &si.arg else {
            continue;
        };
        let Some(ef) = reg.params.get(idx).and_then(|&pv| pre_spec.edge_fact(pv)) else {
            continue;
        };
        if !const_matches_zir_type(cv, &ef.ty) {
            return Err(RtCompileRefusal::InvalidTarget {
                reason: format!(
                    "static constant at parameter {idx} does not match expected type {:?}",
                    ef.ty
                ),
            }
            .into());
        }
        if let (ConstVal::Int(n), Some(dom)) = (cv, ef.domain.as_ref())
            && !int_satisfies_domain(n, dom)
        {
            return Err(RtCompileRefusal::InvalidTarget {
                reason: format!(
                    "static integer constant {n} at parameter {idx} violates domain refinement"
                ),
            }
            .into());
        }
    }
    Ok(())
}

fn const_matches_zir_type(cv: &ConstVal, root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        let matched = match (cv, ty) {
            (_, ZirType::Unknown)
            | (ConstVal::Unit, ZirType::Unit)
            | (ConstVal::Bool(_), ZirType::Bool)
            | (ConstVal::Int(_), ZirType::Int)
            | (ConstVal::Rat(_), ZirType::Rat)
            | (ConstVal::F64(_), ZirType::F64)
            | (ConstVal::F32(_), ZirType::F32)
            | (ConstVal::Str(_), ZirType::Str)
            | (ConstVal::Bytes(_), ZirType::Bytes)
            | (ConstVal::Atom(_), ZirType::Atom(None)) => true,
            (ConstVal::Atom(s), ZirType::Atom(Some(exp))) => s == exp,
            (_, ZirType::Union(alts)) => {
                stack.extend(alts.iter());
                false
            }
            _ => false,
        };
        if matched {
            return true;
        }
    }
    false
}

fn int_satisfies_domain(n: &Int, dom: &DomainSummary) -> bool {
    if dom.is_bottom {
        return false;
    }
    if let Some(iv) = &dom.interval
        && (iv.lo.as_ref().is_some_and(|lo| n < lo) || iv.hi.as_ref().is_some_and(|hi| n > hi))
    {
        return false;
    }
    if let Some(cong) = &dom.congruence {
        if cong.modulus.is_zero() {
            if n != &cong.rem {
                return false;
            }
        } else if n.mod_floor(&cong.modulus).ok().as_ref() != Some(&cong.rem) {
            return false;
        }
    }
    dom.finite_set.as_ref().is_none_or(|fset| fset.contains(n))
}

const DOM_PRE_SPEC_STRUCT: &str = "zed.stage.rt_compile.pre_spec_struct.v1";

/// Computes `(alpha_inv_digest, structural_alpha_digest)` for `pre_spec` in `O(V + E)`.
///
/// `structural_alpha_digest` remains strictly independent of binder names, `SymId`
/// allocation order, and `Span`s while committing to the ordered `funcs`, `regions`,
/// `nodes`, and `values` tables so `FuncId`/`ValueId`/`NodeId`-indexed cache keys
/// and `BtaSeeds` cannot collide across reordered or renumbered arenas.
pub(crate) fn hash_pre_spec_structural(
    pre_spec: &ZirModule,
    interner: &Interner,
) -> Result<(Digest, Digest), ZirError> {
    let (pre_spec_hash, func_digests) = alpha_hash_module_with_funcs(pre_spec, interner)?;
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(DOM_PRE_SPEC_STRUCT);
    h.write_digest(pre_spec_hash);
    match pre_spec.entry {
        None => h.write_tag(0),
        Some(fid) => {
            h.write_tag(1);
            h.write_u32(fid.0);
        }
    }
    h.write_u64(pre_spec.funcs.len() as u64);
    for (fid, f) in pre_spec.funcs.iter_enumerated() {
        h.write_u32(f.body.0);
        h.write_bool(f.exported);
        if let Some(fd) = func_digests.get(fid) {
            h.write_digest(*fd);
        }
    }
    hash_ordered_regions_and_nodes(&mut h, pre_spec, interner);
    hash_ordered_values(&mut h, pre_spec, interner);
    Ok((pre_spec_hash, h.finish()))
}

fn hash_ordered_regions_and_nodes(h: &mut Hasher, pre_spec: &ZirModule, interner: &Interner) {
    h.write_u64(pre_spec.regions.len() as u64);
    for (_, r) in pre_spec.regions.iter_enumerated() {
        hash_region_kind(h, r.kind);
        write_val_ids(h, &r.params);
        write_node_ids(h, &r.nodes);
        write_val_ids(h, &r.results);
    }
    h.write_u64(pre_spec.nodes.len() as u64);
    for (nid, n) in pre_spec.nodes.iter_enumerated() {
        h.write_u32(n.region.0);
        write_val_ids(h, pre_spec.node_inputs(nid).unwrap_or(&[]));
        write_val_ids(h, pre_spec.node_outputs(nid).unwrap_or(&[]));
        hash_structural_node_kind(h, pre_spec, n.kind, interner);
    }
}

fn hash_structural_node_kind(
    h: &mut Hasher,
    pre_spec: &ZirModule,
    kind: NodeKind,
    interner: &Interner,
) {
    match kind {
        NodeKind::Const(cid) => {
            h.write_tag(0);
            if let Some(cv) = pre_spec.const_val(cid) {
                hash_const(h, cv, interner);
            }
        }
        NodeKind::Prim(op) => {
            h.write_tag(1);
            hash_prim_op(h, op, interner);
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            h.write_tag(2);
            h.write_u32(body.0);
            h.write_u32(param_count);
            h.write_u32(result_count);
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            h.write_tag(3);
            h.write_u32(fid.0);
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => h.write_tag(4),
        NodeKind::PortCall { port, op } => {
            h.write_tag(11);
            h.write_str(interner.resolve_or_empty(port));
            h.write_u8(match op {
                PortOp::Read => 0,
                PortOp::Push => 1,
                PortOp::Sync => 2,
            });
        }
        NodeKind::LoadParam { index } => {
            h.write_tag(12);
            h.write_u32(index);
        }
        NodeKind::Return => h.write_tag(13),
        other => hash_structural_ctrl_kind(h, pre_spec, other, interner),
    }
}

fn hash_structural_ctrl_kind(
    h: &mut Hasher,
    pre_spec: &ZirModule,
    kind: NodeKind,
    interner: &Interner,
) {
    match kind {
        NodeKind::Gamma { branches } => {
            h.write_tag(5);
            write_region_span(h, pre_spec, branches);
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            h.write_tag(6);
            h.write_u8(match op {
                ParBoolOp::And => 0,
                ParBoolOp::Or => 1,
            });
            h.write_bool(full_scan);
            write_region_span(h, pre_spec, branches);
        }
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => {
            h.write_tag(7);
            h.write_u8(join_mode.to_tag());
            h.write_u8(fork_mode.to_tag());
            h.write_u32(spec_arm_mask);
            write_region_span(h, pre_spec, branches);
        }
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => {
            h.write_tag(8);
            h.write_u8(fork_mode.to_tag());
            h.write_u32(schedule_idx);
            write_region_span(h, pre_spec, chunks);
        }
        NodeKind::Theta { body } => {
            h.write_tag(9);
            h.write_u32(body.0);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            h.write_tag(10);
            h.write_u32(body.0);
            let arm_list = pre_spec.else_arms(arms).unwrap_or(&[]);
            h.write_u64(arm_list.len() as u64);
            for arm in arm_list {
                h.write_str(interner.resolve_or_empty(arm.atom));
                h.write_u32(arm.handler.0);
            }
            match default_arm {
                None => h.write_tag(0),
                Some(d) => {
                    h.write_tag(1);
                    h.write_u32(d.0);
                }
            }
        }
        _ => {}
    }
}

fn hash_ordered_values(h: &mut Hasher, pre_spec: &ZirModule, interner: &Interner) {
    let empty_depths: DenseMap<RegionId, u32> = DenseMap::new();
    h.write_u64(pre_spec.values.len() as u64);
    for (vid, v) in pre_spec.values.iter_enumerated() {
        h.write_u32(v.region.0);
        match v.origin {
            ValueOrigin::RegionParam { region, index } => {
                h.write_tag(0);
                h.write_u32(region.0);
                h.write_u32(index);
            }
            ValueOrigin::NodeOutput { node, index } => {
                h.write_tag(1);
                h.write_u32(node.0);
                h.write_u32(index);
            }
        }
        if let Some(fact) = pre_spec.edge_fact(vid) {
            hash_edge_fact(h, fact, interner, &empty_depths);
            match fact.alias {
                AliasClass::Region(rid) => {
                    h.write_tag(1);
                    h.write_u32(rid.0);
                }
                _ => h.write_tag(0),
            }
        }
    }
}

fn write_val_ids(h: &mut Hasher, vals: &[ValueId]) {
    h.write_u64(vals.len() as u64);
    for &v in vals {
        h.write_u32(v.0);
    }
}

fn write_node_ids(h: &mut Hasher, nodes: &[NodeId]) {
    h.write_u64(nodes.len() as u64);
    for &n in nodes {
        h.write_u32(n.0);
    }
}

fn write_region_span(h: &mut Hasher, pre_spec: &ZirModule, span: IdSpan) {
    let regs = pre_spec.gamma_branches(span).unwrap_or(&[]);
    h.write_u64(regs.len() as u64);
    for &r in regs {
        h.write_u32(r.0);
    }
}
