//! Real `ElseHandle` fault-handling analysis for `zedc test --fault-all` (`super::hardening`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use crate::cover_and_ports::port_op_label;

use super::hardening::FaultSiteInfo;

#[derive(Clone, Default)]
struct HandlerCtx {
    catches_all: bool,
    atoms: BTreeSet<SymId>,
}

impl HandlerCtx {
    fn merged_with(&self, sibling: &Self) -> Self {
        let mut out = self.clone();
        out.catches_all |= sibling.catches_all;
        out.atoms.extend(sibling.atoms.iter().copied());
        out
    }

    fn covers(&self, required: &[SymId]) -> bool {
        if self.catches_all {
            return true;
        }
        if required.is_empty() {
            !self.atoms.is_empty()
        } else {
            required.iter().all(|a| self.atoms.contains(a))
        }
    }
}

/// Scans all ZIR functions iteratively, tracking enclosing and sibling
/// [`NodeKind::ElseHandle`] coverage for every `PortCall`, `Div`, `Mod`, and
/// `ArrayGet` fault site.
pub(super) fn collect_fault_sites(module: &ZirModule, interner: &Interner) -> Vec<FaultSiteInfo> {
    let div_by_zero = interner.get("divByZero");
    let out_of_bounds = interner.get("outOfBounds");
    let mut sites = Vec::new();
    for (_fid, fdef) in module.funcs.iter_enumerated() {
        let mut stack: Vec<(RegionId, HandlerCtx)> = vec![(fdef.body, HandlerCtx::default())];
        while let Some((rid, ctx)) = stack.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            let sibling_handlers = collect_sibling_else_handlers(module, &reg.nodes);
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                match &node.kind {
                    NodeKind::PortCall { op, .. } => {
                        let _ = port_op_label(*op);
                        let handled = if matches!(op, zed_zir::PortOp::Sync)
                            && !any_output_may_emit_atom(module, nid)
                        {
                            true
                        } else {
                            let eff =
                                effective_handler_for_node(module, nid, &ctx, &sibling_handlers);
                            let req = output_atom_syms(module, nid);
                            eff.covers(&req)
                        };
                        sites.push(FaultSiteInfo { handled });
                    }
                    NodeKind::Prim(op @ (PrimOp::Div | PrimOp::Mod | PrimOp::ArrayGet)) => {
                        let req_atom = if matches!(op, PrimOp::ArrayGet) {
                            out_of_bounds
                        } else {
                            div_by_zero
                        };
                        let handled = if !output_may_emit_atom(module, nid, req_atom) {
                            true
                        } else {
                            let eff =
                                effective_handler_for_node(module, nid, &ctx, &sibling_handlers);
                            match req_atom {
                                Some(sym) => eff.covers(&[sym]),
                                None => eff.catches_all,
                            }
                        };
                        sites.push(FaultSiteInfo { handled });
                    }
                    _ => {}
                }
                push_child_regions_with_ctx(module, &node.kind, &ctx, &mut stack);
            }
        }
    }
    sites
}

fn collect_sibling_else_handlers(
    module: &ZirModule,
    nodes: &[NodeId],
) -> FastHashMap<ValueId, HandlerCtx> {
    let mut map: FastHashMap<ValueId, HandlerCtx> = FastHashMap::default();
    for &nid in nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        if let NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } = node.kind
            && let Some(body_reg) = module.regions.get(body)
        {
            let h = else_handle_ctx(module, arms, default_arm);
            for &rv in &body_reg.results {
                map.entry(rv)
                    .and_modify(|cur| {
                        cur.catches_all |= h.catches_all;
                        cur.atoms.extend(h.atoms.iter().copied());
                    })
                    .or_insert_with(|| h.clone());
            }
        }
    }
    map
}

fn else_handle_ctx(
    module: &ZirModule,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
) -> HandlerCtx {
    let mut h = HandlerCtx {
        catches_all: default_arm.is_some(),
        atoms: BTreeSet::new(),
    };
    if let Some(slice) = module.else_arms(arms) {
        for arm in slice {
            h.atoms.insert(arm.atom);
        }
    }
    h
}

fn effective_handler_for_node(
    module: &ZirModule,
    nid: NodeId,
    enclosing: &HandlerCtx,
    siblings: &FastHashMap<ValueId, HandlerCtx>,
) -> HandlerCtx {
    let mut eff = enclosing.clone();
    for &out in module.node_outputs(nid).unwrap_or(&[]) {
        if let Some(sib) = siblings.get(&out) {
            eff = eff.merged_with(sib);
        }
    }
    eff
}

fn output_atom_syms(module: &ZirModule, nid: NodeId) -> Vec<SymId> {
    let mut atoms = Vec::new();
    for &out in module.node_outputs(nid).unwrap_or(&[]) {
        if let Some(fact) = module.edge_fact(out) {
            collect_type_atoms(&fact.ty, &mut atoms);
        }
    }
    atoms
}

fn collect_type_atoms(ty: &ZirType, out: &mut Vec<SymId>) {
    match ty {
        ZirType::Atom(Some(sym)) => out.push(*sym),
        ZirType::Union(members) => {
            for m in members {
                if let ZirType::Atom(Some(sym)) = m {
                    out.push(*sym);
                }
            }
        }
        _ => {}
    }
}

fn any_output_may_emit_atom(module: &ZirModule, nid: NodeId) -> bool {
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    if outputs.is_empty() {
        return true;
    }
    outputs.iter().any(|&out| {
        let Some(fact) = module.edge_fact(out) else {
            return true;
        };
        match &fact.ty {
            ZirType::Unknown | ZirType::Atom(_) => true,
            ZirType::Union(members) => members
                .iter()
                .any(|m| matches!(m, ZirType::Unknown | ZirType::Atom(_))),
            _ => false,
        }
    })
}

fn output_may_emit_atom(module: &ZirModule, nid: NodeId, atom: Option<SymId>) -> bool {
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    let Some(&out) = outputs.first() else {
        return true;
    };
    let Some(fact) = module.edge_fact(out) else {
        return true;
    };
    match &fact.ty {
        ZirType::Unknown => true,
        ZirType::Atom(None) => true,
        ZirType::Atom(Some(s)) => atom.is_none_or(|a| *s == a),
        ZirType::Union(members) => members.iter().any(|m| match m {
            ZirType::Unknown | ZirType::Atom(None) => true,
            ZirType::Atom(Some(s)) => atom.is_none_or(|a| *s == a),
            _ => false,
        }),
        _ => false,
    }
}

fn push_child_regions_with_ctx(
    module: &ZirModule,
    kind: &NodeKind,
    ctx: &HandlerCtx,
    stack: &mut Vec<(RegionId, HandlerCtx)>,
) {
    match *kind {
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let inner = ctx.merged_with(&else_handle_ctx(module, arms, default_arm));
            stack.push((body, inner));
            if let Some(slice) = module.else_arms(arms) {
                for arm in slice {
                    stack.push((arm.handler, ctx.clone()));
                }
            }
            if let Some(def) = default_arm {
                stack.push((def, ctx.clone()));
            }
        }
        NodeKind::Lambda { body, .. } => {
            stack.push((body, HandlerCtx::default()));
        }
        NodeKind::Theta { body } => {
            stack.push((body, ctx.clone()));
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            if let Some(brs) = module.gamma_branches(branches) {
                for &br in brs {
                    stack.push((br, ctx.clone()));
                }
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_intern::Interner;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, PortOp, RegionKind};

    #[test]
    fn any_output_may_emit_atom_covers_empty_unknown_atom_union_and_scalar() -> anyhow::Result<()> {
        let mut it = Interner::new();
        let p = it.intern("p");
        let sp = Span::synthetic();
        let mut b = ModuleBuilder::new();
        let (r0, _) = b.create_region(RegionKind::Function, &[])?;
        let (n_empty, _) = b.emit_port_call(r0, p, PortOp::Sync, &[], &[], sp)?;
        let (n_unk, _) = b.emit_port_call(r0, p, PortOp::Sync, &[], &[EdgeFact::unknown()], sp)?;
        let (n_atom, _) = b.emit_port_call(
            r0,
            p,
            PortOp::Sync,
            &[],
            &[EdgeFact::typed(ZirType::Atom(None))],
            sp,
        )?;
        let (n_u, _) = b.emit_port_call(
            r0,
            p,
            PortOp::Sync,
            &[],
            &[EdgeFact::typed(ZirType::Union(vec![
                ZirType::Int,
                ZirType::Atom(None),
            ]))],
            sp,
        )?;
        let (n_int, _) = b.emit_port_call(
            r0,
            p,
            PortOp::Sync,
            &[],
            &[EdgeFact::typed(ZirType::Int)],
            sp,
        )?;
        let m = b.finish();
        assert!(any_output_may_emit_atom(&m, n_empty));
        assert!(any_output_may_emit_atom(&m, n_unk));
        assert!(any_output_may_emit_atom(&m, n_atom));
        assert!(any_output_may_emit_atom(&m, n_u));
        assert!(!any_output_may_emit_atom(&m, n_int));
        assert!(output_may_emit_atom(&m, n_empty, None));
        assert!(output_may_emit_atom(&m, n_unk, None));
        assert!(output_may_emit_atom(&m, n_atom, None));
        assert!(output_may_emit_atom(&m, n_u, None));
        assert!(!output_may_emit_atom(&m, n_int, None));
        assert!(output_may_emit_atom(&m, n_atom, Some(p)));
        assert!(output_may_emit_atom(&m, n_u, Some(p)));
        assert!(!output_may_emit_atom(&m, n_int, Some(p)));
        let mut atoms = Vec::new();
        collect_type_atoms(&ZirType::Atom(Some(p)), &mut atoms);
        collect_type_atoms(
            &ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(p))]),
            &mut atoms,
        );
        collect_type_atoms(&ZirType::Int, &mut atoms);
        assert_eq!(atoms.len(), 2);
        Ok(())
    }
}
