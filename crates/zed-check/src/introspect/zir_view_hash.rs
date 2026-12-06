//! Iterative `O(V + E)` α-invariant BLAKE3 node content-address computation
//! for [`super::zir_view::ZirView`] (`design/04-06 §8.2`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use super::zir_view::ZirRef;

/// Computes canonical α-invariant BLAKE3 node digests for every node in
/// `module` in one iterative `O(V + E)` pass (cycle-safe, independent of
/// binder names and arena `NodeId` numbering).
pub(crate) fn compute_node_digests(
    module: &ZirModule,
    interner: &Interner,
    decls: &FastHashMap<FuncId, ZirRef>,
) -> Vec<Digest> {
    let n = module.nodes.len();
    let mut digests = vec![Digest::from_bytes([0u8; 32]); n];
    let mut visited = vec![false; n];
    let mut computed = vec![false; n];
    let mut stack: Vec<(NodeId, bool)> = Vec::new();
    for raw in 0..n {
        if visited[raw] {
            continue;
        }
        stack.push((NodeId::from_u32(raw as u32), false));
        while let Some((cur, ready)) = stack.pop() {
            let idx = cur.index();
            if computed[idx] {
                continue;
            }
            if ready {
                if let Some(node) = module.nodes.get(cur) {
                    digests[idx] = hash_single_node(module, interner, decls, &digests, cur, node);
                }
                computed[idx] = true;
                continue;
            }
            if visited[idx] {
                continue;
            }
            visited[idx] = true;
            stack.push((cur, true));
            if let Some(node) = module.nodes.get(cur) {
                push_hash_deps(module, cur, node, &visited, &mut stack);
            }
        }
    }
    digests
}

fn push_hash_deps(
    module: &ZirModule,
    nid: NodeId,
    node: &zed_zir::Node,
    visited: &[bool],
    stack: &mut Vec<(NodeId, bool)>,
) {
    push_value_producers(
        module,
        module.node_inputs(nid).unwrap_or_default(),
        visited,
        stack,
    );
    match node.kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
            push_region_result_producers(module, body, visited, stack);
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or_default() {
                push_region_result_producers(module, br, visited, stack);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push_region_result_producers(module, body, visited, stack);
            for arm in module.else_arms(arms).unwrap_or_default() {
                push_region_result_producers(module, arm.handler, visited, stack);
            }
            if let Some(def_reg) = default_arm {
                push_region_result_producers(module, def_reg, visited, stack);
            }
        }
        _ => {}
    }
}

fn push_region_result_producers(
    module: &ZirModule,
    region: RegionId,
    visited: &[bool],
    stack: &mut Vec<(NodeId, bool)>,
) {
    if let Some(reg) = module.regions.get(region) {
        push_value_producers(module, &reg.results, visited, stack);
    }
}

fn push_value_producers(
    module: &ZirModule,
    vals: &[ValueId],
    visited: &[bool],
    stack: &mut Vec<(NodeId, bool)>,
) {
    for &v in vals {
        if let Some(vdef) = module.values.get(v)
            && let ValueOrigin::NodeOutput { node: prod, .. } = vdef.origin
            && let Some(&seen) = visited.get(prod.index())
            && !seen
        {
            stack.push((prod, false));
        }
    }
}

fn hash_single_node(
    module: &ZirModule,
    interner: &Interner,
    decls: &FastHashMap<FuncId, ZirRef>,
    digests: &[Digest],
    nid: NodeId,
    node: &zed_zir::Node,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    hash_node_kind(&mut h, module, interner, decls, digests, node.kind);
    hash_value_slice(
        &mut h,
        module,
        digests,
        module.node_inputs(nid).unwrap_or_default(),
    );
    h.finish()
}

fn hash_node_kind(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    decls: &FastHashMap<FuncId, ZirRef>,
    digests: &[Digest],
    kind: NodeKind,
) {
    match kind {
        NodeKind::Const(cid) => {
            h.write_tag(0x01);
            if let Some(cv) = module.const_val(cid) {
                hash_const_val(h, cv, interner);
            }
        }
        NodeKind::Prim(op) => {
            h.write_tag(0x02);
            hash_prim_op_canonical(h, op, interner);
        }
        NodeKind::Apply { target } => hash_apply_target(h, decls, target),
        NodeKind::PortCall { port, op } => {
            h.write_tag(0x08);
            h.write_str(interner.resolve(port).unwrap_or(""));
            h.write_u8(op as u8);
        }
        NodeKind::LoadParam { index } => {
            h.write_tag(0x09);
            h.write_u32(index);
        }
        NodeKind::Return => h.write_tag(0x0A),
        other => hash_structured_kind(h, module, interner, digests, other),
    }
}

fn hash_apply_target(h: &mut Hasher, decls: &FastHashMap<FuncId, ZirRef>, target: ApplyTarget) {
    h.write_tag(0x04);
    match target {
        ApplyTarget::Direct(fid) => {
            h.write_u8(1);
            if let Some(r) = decls.get(&fid) {
                h.write_str(&r.unit_name);
                h.write_str(&r.decl_name);
                h.write_u32(r.written_pos);
            } else {
                h.write_u32(fid.0);
            }
        }
        ApplyTarget::Indirect => h.write_u8(2),
    }
}

fn hash_structured_kind(
    h: &mut Hasher,
    module: &ZirModule,
    interner: &Interner,
    digests: &[Digest],
    kind: NodeKind,
) {
    match kind {
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            h.write_tag(0x03);
            h.write_u32(param_count);
            h.write_u32(result_count);
            hash_region_results(h, module, digests, body);
        }
        NodeKind::Gamma { branches } => {
            h.write_tag(0x05);
            let brs = module.gamma_branches(branches).unwrap_or_default();
            h.write_u32(brs.len() as u32);
            for &br in brs {
                hash_region_results(h, module, digests, br);
            }
        }
        NodeKind::Theta { body } => {
            h.write_tag(0x06);
            hash_region_results(h, module, digests, body);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            h.write_tag(0x07);
            hash_region_results(h, module, digests, body);
            let arm_list = module.else_arms(arms).unwrap_or_default();
            h.write_u32(arm_list.len() as u32);
            for arm in arm_list {
                h.write_str(interner.resolve(arm.atom).unwrap_or(""));
                hash_region_results(h, module, digests, arm.handler);
            }
            h.write_bool(default_arm.is_some());
            if let Some(def_reg) = default_arm {
                hash_region_results(h, module, digests, def_reg);
            }
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            h.write_tag(0x0B);
            h.write_u8(op as u8);
            h.write_bool(full_scan);
            let brs = module.par_bool_branches(branches).unwrap_or_default();
            h.write_u32(brs.len() as u32);
            for &br in brs {
                hash_region_results(h, module, digests, br);
            }
        }
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            hash_par_fork_or_dag_kind(h, module, digests, kind);
        }
        _ => {}
    }
}

fn hash_par_fork_or_dag_kind(
    h: &mut Hasher,
    module: &ZirModule,
    digests: &[Digest],
    kind: NodeKind,
) {
    match kind {
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => {
            h.write_tag(0x0C);
            h.write_u8(join_mode.to_tag());
            h.write_u8(fork_mode.to_tag());
            h.write_u32(spec_arm_mask);
            let brs = module.par_fork_branches(branches).unwrap_or_default();
            h.write_u32(brs.len() as u32);
            for &br in brs {
                hash_region_results(h, module, digests, br);
            }
        }
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => {
            h.write_tag(0x0D);
            h.write_u8(fork_mode.to_tag());
            h.write_u32(schedule_idx);
            let chs = module.dag_schedule_chunks(chunks).unwrap_or_default();
            h.write_u32(chs.len() as u32);
            for &ch in chs {
                hash_region_results(h, module, digests, ch);
            }
        }
        _ => {}
    }
}

fn hash_region_results(h: &mut Hasher, module: &ZirModule, digests: &[Digest], region: RegionId) {
    if let Some(reg) = module.regions.get(region) {
        h.write_u32(reg.params.len() as u32);
        hash_value_slice(h, module, digests, &reg.results);
    }
}

fn hash_value_slice(h: &mut Hasher, module: &ZirModule, digests: &[Digest], vals: &[ValueId]) {
    h.write_u32(vals.len() as u32);
    for &v in vals {
        if let Some(vdef) = module.values.get(v) {
            match vdef.origin {
                ValueOrigin::RegionParam { index, .. } => {
                    h.write_u8(0);
                    h.write_u32(index);
                }
                ValueOrigin::NodeOutput { node: prod, index } => {
                    h.write_u8(1);
                    if let Some(&d) = digests.get(prod.index()) {
                        h.write_digest(d);
                    }
                    h.write_u32(index);
                }
            }
        }
    }
}

fn hash_const_val(h: &mut Hasher, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => h.write_tag(0x01),
        ConstVal::Bool(b) => {
            h.write_tag(0x02);
            h.write_bool(*b);
        }
        ConstVal::Int(i) => {
            h.write_tag(0x03);
            h.write_str(&i.to_string());
        }
        ConstVal::Rat(r) => {
            h.write_tag(0x04);
            h.write_str(&r.to_string());
        }
        ConstVal::F64(f) => {
            h.write_tag(0x05);
            h.write_u64(f.to_bits());
        }
        ConstVal::F32(f) => {
            h.write_tag(0x06);
            h.write_u32(f.to_bits());
        }
        ConstVal::Str(s) => {
            h.write_tag(0x07);
            h.write_str(s);
        }
        ConstVal::Bytes(bs) => {
            h.write_tag(0x08);
            h.write_bytes(bs);
        }
        ConstVal::Atom(sym) => {
            h.write_tag(0x09);
            h.write_str(interner.resolve(*sym).unwrap_or(""));
        }
    }
}

fn hash_prim_op_canonical(h: &mut Hasher, op: PrimOp, interner: &Interner) {
    match op {
        PrimOp::AtomWrap(sym) => {
            h.write_tag(0x01);
            h.write_str(interner.resolve(sym).unwrap_or(""));
        }
        PrimOp::AtomIs(sym) => {
            h.write_tag(0x02);
            h.write_str(interner.resolve(sym).unwrap_or(""));
        }
        PrimOp::RecordGet(sym) => {
            h.write_tag(0x03);
            h.write_str(interner.resolve(sym).unwrap_or(""));
        }
        PrimOp::RecordWith(sym) => {
            h.write_tag(0x04);
            h.write_str(interner.resolve(sym).unwrap_or(""));
        }
        other => {
            h.write_tag(0x05);
            h.write_str(&format!("{other:?}"));
        }
    }
}
