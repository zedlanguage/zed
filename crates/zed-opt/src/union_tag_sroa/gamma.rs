//! Standalone non-escaping `Gamma` 2-variant scalar+atom union SROA (`O(|V| + |E|)`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::wave_o8_util::{alloc_value, push_value_pool};

use super::UnionTagSroaReport;
use super::analyze::{
    ScalarAtomUnion, UnionUsePlan, classify_scalar_atom_union, collect_union_uses,
    const_or_typed_atom, is_known_scalar, join_scalar_fact,
};
use super::rewrite::{apply_union_use_rewrites, emit_const};

#[derive(Clone, Copy)]
enum GammaArm {
    Atom,
    Scalar(ValueId),
}

struct GammaPlan {
    union: ScalarAtomUnion,
    scalar_fact: EdgeFact,
    arms: Vec<(RegionId, GammaArm)>,
    uses: UnionUsePlan,
}

/// Splits a standalone pure 1-output `Gamma` node whose output is a non-escaping
/// 2-variant `{ scalar, #atom }` union into a 2-output `(bool, scalar)` `Gamma`.
pub(crate) fn split_gamma_union(
    module: &mut ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
    in_crypto: &[bool],
    report: &mut UnionTagSroaReport,
) {
    let Some(plan) = analyze_gamma_union(module, parent_rid, gamma_nid, branches, in_crypto) else {
        return;
    };
    apply_gamma_union(module, parent_rid, gamma_nid, plan, report);
}

fn analyze_gamma_union(
    module: &ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    branches: IdSpan,
    in_crypto: &[bool],
) -> Option<GammaPlan> {
    let outs = module.node_outputs(gamma_nid)?;
    if outs.len() != 1 {
        return None;
    }
    let g_out = outs[0];
    let union = classify_scalar_atom_union(module.edge_fact(g_out)?)?;
    let brs = module.gamma_branches(branches)?;
    let (mut arms, mut samples) = (Vec::with_capacity(brs.len()), Vec::new());
    for &br in brs {
        if in_crypto.get(br.index()).copied().unwrap_or(false) {
            return None;
        }
        let breg = module.regions.get(br)?;
        if breg.results.len() != 1 {
            return None;
        }
        let rv = breg.results[0];
        if const_or_typed_atom(module, rv) == Some(union.atom) {
            arms.push((br, GammaArm::Atom));
        } else if is_known_scalar(module, rv, union.scalar) {
            samples.push(rv);
            arms.push((br, GammaArm::Scalar(rv)));
        } else {
            return None;
        }
    }
    if arms.is_empty() {
        return None;
    }
    let uses = collect_union_uses(module, parent_rid, g_out, union, in_crypto, false, &[])?;
    if uses.tag_tests.is_empty() {
        return None;
    }
    let scalar_fact = join_scalar_fact(module, union.scalar, &samples);
    Some(GammaPlan {
        union,
        scalar_fact,
        arms,
        uses,
    })
}

fn apply_gamma_union(
    module: &mut ZirModule,
    parent_rid: RegionId,
    gamma_nid: NodeId,
    plan: GammaPlan,
    report: &mut UnionTagSroaReport,
) {
    let span = module.node_span(gamma_nid).unwrap_or_else(Span::synthetic);
    let h_out = alloc_value(
        module,
        parent_rid,
        ValueOrigin::NodeOutput {
            node: gamma_nid,
            index: 0,
        },
        EdgeFact::typed(ZirType::Bool),
    );
    let p_out = alloc_value(
        module,
        parent_rid,
        ValueOrigin::NodeOutput {
            node: gamma_nid,
            index: 1,
        },
        plan.scalar_fact.clone(),
    );
    for (br, arm) in plan.arms {
        let mut bnodes = Vec::new();
        let (ah, ap) = match arm {
            GammaArm::Atom => {
                let h = emit_const(
                    module,
                    br,
                    ConstVal::Bool(false),
                    EdgeFact::typed(ZirType::Bool),
                    span,
                    &mut bnodes,
                );
                let (dc, _) = plan.union.scalar.dummy_const();
                (
                    h,
                    emit_const(module, br, dc, plan.scalar_fact.clone(), span, &mut bnodes),
                )
            }
            GammaArm::Scalar(v) => (
                emit_const(
                    module,
                    br,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    span,
                    &mut bnodes,
                ),
                v,
            ),
        };
        if let Some(breg) = module.regions.get_mut(br) {
            breg.nodes.extend(bnodes);
            breg.results = vec![ah, ap];
        }
    }
    let out_span = push_value_pool(module, &[h_out, p_out]);
    if let Some(node) = module.nodes.get_mut(gamma_nid) {
        node.outputs = out_span;
    }
    let no_exempt = FastHashSet::default();
    report.tag_checks_folded += apply_union_use_rewrites(
        module,
        parent_rid,
        &plan.uses,
        plan.union,
        h_out,
        p_out,
        &plan.scalar_fact,
        &no_exempt,
        span,
    );
    report.gamma_joins_split += 1;
}
