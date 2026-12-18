//! Direct and tagged-switch `ApplyTarget::Indirect` rewriters for
//! [`crate::closure_defunc`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_span::Span;
use zed_zir::{
    ApplyTarget, EdgeFact, FuncId, IdSpan, Node, NodeId, NodeKind, Region, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirModule,
};

use crate::closure_defunc::clone::{alloc_value, push_region_pool, push_value_pool};
use crate::closure_defunc::plan::{CapRef, SwitchVariant};
use crate::closure_defunc::rewrite::CapEnv;
use crate::closure_defunc::verify::{ClosureDefuncCertEntry, DevirtMode};

pub(crate) fn rewrite_direct_apply(
    module: &mut ZirModule,
    apply_nid: NodeId,
    spec_fid: FuncId,
    cap_vals: &[ValueId],
) {
    let old_in = module.node_inputs(apply_nid).unwrap_or(&[]).to_vec();
    let mut new_in = Vec::with_capacity(old_in.len().saturating_sub(1) + cap_vals.len());
    if old_in.len() > 1 {
        new_in.extend_from_slice(&old_in[1..]);
    }
    new_in.extend_from_slice(cap_vals);
    let in_span = push_value_pool(module, &new_in);
    let _ = module.nodes.get_mut(apply_nid).map(|n| {
        n.kind = NodeKind::Apply {
            target: ApplyTarget::Direct(spec_fid),
        };
        n.inputs = in_span;
    });
}

pub(crate) fn rewrite_switch_apply(
    module: &mut ZirModule,
    apply_nid: NodeId,
    tag_ref: CapRef,
    variants: &[SwitchVariant],
    spec_funcs: &BTreeMap<NodeId, FuncId>,
    env: &CapEnv,
) -> Option<ClosureDefuncCertEntry> {
    let tag_vid = env.resolve(tag_ref)?;
    let old_in = module.node_inputs(apply_nid).unwrap_or(&[]).to_vec();
    let old_out = module.node_outputs(apply_nid).unwrap_or(&[]).to_vec();
    let call_args = old_in.get(1..).unwrap_or(&[]).to_vec();
    let out_facts: Vec<EdgeFact> = old_out
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let span = module.node_span(apply_nid).unwrap_or(Span::synthetic());

    let mut fwd_vals = call_args.clone();
    let mut val_to_fwd_pos: BTreeMap<ValueId, usize> = BTreeMap::new();
    let mut resolved_variants = Vec::with_capacity(variants.len());
    for v in variants {
        let caps = env.resolve_all(&v.captures)?;
        let mut cap_pos = Vec::with_capacity(caps.len());
        for cv in caps {
            let pos = *val_to_fwd_pos.entry(cv).or_insert_with(|| {
                let p = fwd_vals.len();
                fwd_vals.push(cv);
                p
            });
            cap_pos.push(pos);
        }
        resolved_variants.push((v, cap_pos));
    }

    let mut br_rids = Vec::with_capacity(variants.len());
    let mut source_lambdas = Vec::with_capacity(variants.len());
    let mut specialized_funcs = Vec::with_capacity(variants.len());
    let mut capture_counts = Vec::with_capacity(variants.len());

    for (v, cap_pos) in resolved_variants {
        let spec_fid = *spec_funcs.get(&v.lambda_nid)?;
        let br_rid = emit_switch_branch(
            module,
            spec_fid,
            &fwd_vals,
            call_args.len(),
            &cap_pos,
            &out_facts,
            span,
        );
        br_rids.push(br_rid);
        source_lambdas.push(v.lambda_nid);
        specialized_funcs.push(spec_fid);
        capture_counts.push(cap_pos.len() as u32);
    }

    let br_span = push_region_pool(module, &br_rids);
    let mut gamma_in = Vec::with_capacity(1 + fwd_vals.len());
    gamma_in.push(tag_vid);
    gamma_in.extend_from_slice(&fwd_vals);
    let in_span = push_value_pool(module, &gamma_in);
    let _ = module.nodes.get_mut(apply_nid).map(|n| {
        n.kind = NodeKind::Gamma { branches: br_span };
        n.inputs = in_span;
    });

    Some(ClosureDefuncCertEntry {
        apply_nid,
        mode: DevirtMode::Switch(variants.len() as u8),
        source_lambdas,
        specialized_funcs,
        capture_counts,
    })
}

fn emit_switch_branch(
    module: &mut ZirModule,
    spec_fid: FuncId,
    fwd_vals: &[ValueId],
    call_arity: usize,
    cap_pos: &[usize],
    out_facts: &[EdgeFact],
    span: Span,
) -> RegionId {
    let br_rid = module.regions.push(Region {
        kind: RegionKind::GammaBranch,
        params: Vec::with_capacity(fwd_vals.len()),
        nodes: Vec::with_capacity(1),
        results: Vec::with_capacity(out_facts.len()),
    });
    let mut br_params = Vec::with_capacity(fwd_vals.len());
    for (p_idx, &fv) in fwd_vals.iter().enumerate() {
        let fact = module.edge_fact(fv).cloned().unwrap_or_default();
        br_params.push(alloc_value(
            module,
            br_rid,
            ValueOrigin::RegionParam {
                region: br_rid,
                index: p_idx as u32,
            },
            None,
            fact,
        ));
    }
    let mut direct_in = Vec::with_capacity(call_arity + cap_pos.len());
    direct_in.extend_from_slice(&br_params[..call_arity]);
    for &pos in cap_pos {
        direct_in.push(br_params[pos]);
    }
    let in_span = push_value_pool(module, &direct_in);
    let call_nid = module.nodes.push(Node {
        region: br_rid,
        kind: NodeKind::Apply {
            target: ApplyTarget::Direct(spec_fid),
        },
        inputs: in_span,
        outputs: IdSpan::EMPTY,
    });
    module.node_spans.push(span);
    let mut call_outs = Vec::with_capacity(out_facts.len());
    for (o_idx, ofact) in out_facts.iter().enumerate() {
        call_outs.push(alloc_value(
            module,
            br_rid,
            ValueOrigin::NodeOutput {
                node: call_nid,
                index: o_idx as u32,
            },
            None,
            ofact.clone(),
        ));
    }
    let out_span = push_value_pool(module, &call_outs);
    let _ = module
        .nodes
        .get_mut(call_nid)
        .map(|cn| cn.outputs = out_span);
    if let Some(reg) = module.regions.get_mut(br_rid) {
        reg.params = br_params;
        reg.nodes.push(call_nid);
        reg.results = call_outs;
    }
    br_rid
}
