//! Per-node [`NodeBta`] derivation and compile-time Hint Ceiling / Proof
//! Erasure enforcement (`design/05-02 §3.7`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, FuncId, NodeKind, PortOp, PrimOp, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::BindingTime;
use crate::bta::reach::{RegionSubtreeSummary, RegionTreeMeta};
use crate::bta::{
    BtaConfig, BtaError, BtaSeeds, FuncBtaSummary, HintEscape, HintEscapeKind, NodeBta, ValueBta,
};

pub(crate) const fn merge_opt_csum(
    a: Option<RegionSubtreeSummary>,
    b: Option<RegionSubtreeSummary>,
) -> Option<RegionSubtreeSummary> {
    match (a, b) {
        (Some(x), Some(y)) => Some(x.merge(y)),
        (Some(x), None) | (None, Some(x)) => Some(x),
        (None, None) => None,
    }
}

/// Returns `true` when values of `root` (or any nested container/union member)
/// could carry an opaque closure at runtime.
pub(crate) fn zir_type_may_contain_closure(root: &ZirType) -> bool {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Function { .. } | ZirType::Unknown => return true,
            ZirType::Tuple(xs) | ZirType::Union(xs) => stack.extend(xs.iter()),
            ZirType::Record(fs) => stack.extend(fs.iter().map(|(_, t)| t)),
            ZirType::Array(e) | ZirType::Set(e) => stack.push(e),
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            _ => {}
        }
    }
    false
}

pub(crate) fn derive_node_bta(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    values: &[ValueBta],
    closure_sums: &[Option<RegionSubtreeSummary>],
    funcs: &[FuncBtaSummary],
    seeds: &BtaSeeds,
) -> Vec<NodeBta> {
    let mut nodes = Vec::with_capacity(module.nodes.len());
    for (nid, node) in module.nodes.iter_enumerated() {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let mut acc = ValueBta::STATIC;
        for &iv in ins {
            acc = acc.join(values.get(iv.index()).copied().unwrap_or_default());
        }
        for &ov in outs {
            acc = acc.join(values.get(ov.index()).copied().unwrap_or_default());
        }
        let is_pure = node_is_pure(module, rmeta, node.kind, ins, closure_sums, funcs, seeds);
        if !is_pure {
            acc = acc.join(ValueBta::DYNAMIC);
        }
        nodes.push(NodeBta {
            bt: acc.bt,
            stage: acc.stage,
            is_pure,
            is_untrusted: acc.is_untrusted,
            is_secret: acc.is_secret,
            is_hint: acc.is_hint,
            is_proof: acc.is_proof,
        });
    }
    nodes
}

fn node_is_pure(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    kind: NodeKind,
    ins: &[ValueId],
    closure_sums: &[Option<RegionSubtreeSummary>],
    funcs: &[FuncBtaSummary],
    seeds: &BtaSeeds,
) -> bool {
    match kind {
        NodeKind::PortCall { port, op } => op == PortOp::Read && seeds.pinned_ports.contains(&port),
        NodeKind::Prim(PrimOp::BoxAllocZeroed | PrimOp::WriteHoleSlot) => false,
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => funcs
            .get(callee.index())
            .is_some_and(|f| f.is_pure_static_callable),
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => ins
            .first()
            .and_then(|c| closure_sums.get(c.index()).copied().flatten())
            .is_some_and(|s| s.is_pure),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => module
            .gamma_branches(branches)
            .unwrap_or(&[])
            .iter()
            .all(|&r| rmeta.region_is_pure(r)),
        NodeKind::Theta { body } => rmeta.region_is_pure(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            rmeta.region_is_pure(body)
                && module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .all(|a| rmeta.region_is_pure(a.handler))
                && default_arm.is_none_or(|d| rmeta.region_is_pure(d))
        }
        NodeKind::Const(_)
        | NodeKind::Prim(_)
        | NodeKind::Lambda { .. }
        | NodeKind::LoadParam { .. }
        | NodeKind::Return => true,
    }
}

/// Validates Hint Ceiling (`§3.7(1)`) and Proof Erasure (`§3.7(2)`):
/// 1. No `is_hint` or `is_proof` value may become `Dynamic`.
/// 2. No unpinned runtime `PortCall` may consume an `is_hint` or `is_proof` value.
/// 3. When `config.reject_exported_proof_return` is enabled, no exported runtime
///    function may return an un-erased `is_proof` witness directly.
pub(crate) fn validate_hint_ceiling(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    values: &[ValueBta],
    seeds: &BtaSeeds,
    config: BtaConfig,
) -> Result<(), BtaError> {
    let mut escapes = Vec::new();
    collect_dynamic_hint_escapes(module, rmeta, values, &mut escapes);
    collect_port_hint_escapes(module, rmeta, values, seeds, &mut escapes);
    if config.reject_exported_proof_return {
        collect_exported_proof_escapes(module, values, &mut escapes);
    }
    if escapes.is_empty() {
        Ok(())
    } else {
        escapes.sort_unstable();
        escapes.dedup();
        Err(BtaError::HintEscapesToDynamic { escapes })
    }
}

fn collect_dynamic_hint_escapes(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    values: &[ValueBta],
    escapes: &mut Vec<HintEscape>,
) {
    for (vid, vdef) in module.values.iter_enumerated() {
        let Some(&vb) = values.get(vid.index()) else {
            continue;
        };
        if (vb.is_hint || vb.is_proof) && matches!(vb.bt, BindingTime::Dynamic) {
            let func = rmeta
                .owner_func
                .get(vdef.region.index())
                .copied()
                .unwrap_or(FuncId(u32::MAX));
            let (node, span) = match vdef.origin {
                ValueOrigin::NodeOutput { node, .. } => (
                    Some(node),
                    module.node_span(node).unwrap_or_else(Span::synthetic),
                ),
                ValueOrigin::RegionParam { .. } => (
                    None,
                    module
                        .funcs
                        .get(func)
                        .map_or_else(Span::synthetic, |f| f.span),
                ),
            };
            escapes.push(HintEscape {
                value: Some(vid),
                node,
                func,
                kind: HintEscapeKind::DynamicFlow,
                span,
            });
        }
    }
}

fn collect_port_hint_escapes(
    module: &ZirModule,
    rmeta: &RegionTreeMeta,
    values: &[ValueBta],
    seeds: &BtaSeeds,
    escapes: &mut Vec<HintEscape>,
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        if let NodeKind::PortCall { port, op } = node.kind
            && !(op == PortOp::Read && seeds.pinned_ports.contains(&port))
        {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if values
                    .get(iv.index())
                    .is_some_and(|vb| vb.is_hint || vb.is_proof)
                {
                    let func = rmeta
                        .owner_func
                        .get(node.region.index())
                        .copied()
                        .unwrap_or(FuncId(u32::MAX));
                    escapes.push(HintEscape {
                        value: Some(iv),
                        node: Some(nid),
                        func,
                        kind: HintEscapeKind::RuntimePortEscape,
                        span: module.node_span(nid).unwrap_or_else(Span::synthetic),
                    });
                }
            }
        }
    }
}

fn collect_exported_proof_escapes(
    module: &ZirModule,
    values: &[ValueBta],
    escapes: &mut Vec<HintEscape>,
) {
    for (fid, func) in module.funcs.iter_enumerated() {
        if !func.exported {
            continue;
        }
        let Some(reg) = module.regions.get(func.body) else {
            continue;
        };
        for &rv in &reg.results {
            if values.get(rv.index()).is_some_and(|vb| vb.is_proof) {
                escapes.push(HintEscape {
                    value: Some(rv),
                    node: None,
                    func: fid,
                    kind: HintEscapeKind::ExportedProofReturn,
                    span: func.span,
                });
            }
        }
    }
}
