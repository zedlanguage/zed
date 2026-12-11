//! Strictly bottom-up DAG-shared proof bridging from an initial e-class to a
//! cost-extracted [`super::super::extract::ExtractedDag`] (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_verify::egraph_verify::{CertJustification, CertNode, CertTermId, SELF_EQUAL_STEP};

use super::super::core::EGraph;
use super::super::extract::{ExtractedDag, ExtractedNode, verify_extracted_dag_acyclic};
use super::super::node::{EAcOp, EClassId, ENode, ENodeId};
use super::CertEmitError;
use super::convert::{ac_to_cert, bin_to_cert, unary_to_cert};
use super::emit::{CertEmitter, rebuild_cert_node_with_children};

struct ExtractedState<'a> {
    tids: &'a [CertTermId],
    rep_nodes: &'a [ENodeId],
    rep_proofs: &'a [Option<u32>],
}

/// Emits a strictly bottom-up proof connecting `initial_root_class`'s creator
/// term to `extracted.root`, returning `(initial_term_id, extracted_root_term_id)`.
pub(crate) fn emit_extracted_proof(
    emitter: &mut CertEmitter<'_>,
    initial_root_class: EClassId,
    extracted: &ExtractedDag,
) -> Result<(CertTermId, CertTermId), CertEmitError> {
    if verify_extracted_dag_acyclic(extracted).is_err() || !extracted.is_postorder() {
        return Err(CertEmitError::MalformedExtractedDag);
    }
    let init_canon = emitter.eg.find_immutable(initial_root_class)?;
    let root_idx = extracted.root.0 as usize;
    let ext_root_canon = emitter
        .eg
        .find_immutable(extracted.source_classes[root_idx])?;
    if init_canon != ext_root_canon {
        return Err(CertEmitError::NotEquivalent);
    }

    let n = extracted.nodes.len();
    let mut ext_tids = vec![CertTermId(0); n];
    let mut ext_rep_nodes = vec![ENodeId(0); n];
    let mut ext_rep_proofs: Vec<Option<u32>> = vec![None; n];

    for i in 0..n {
        let src_cls = emitter.eg.find_immutable(extracted.source_classes[i])?;
        let ext_node = &extracted.nodes[i];
        let ext_tid = emitter.intern(extracted_to_cert(ext_node, &ext_tids))?;
        ext_tids[i] = ext_tid;

        let chosen =
            locate_extracted_enode(emitter.eg, src_cls, ext_node, &extracted.source_classes)
                .ok_or(CertEmitError::ExtractedNodeNotFound {
                    index: i,
                    class: src_cls,
                })?;
        let state = ExtractedState {
            tids: &ext_tids,
            rep_nodes: &ext_rep_nodes,
            rep_proofs: &ext_rep_proofs,
        };
        let chosen_to_ext = prove_chosen_to_extracted(emitter, chosen, ext_node, ext_tid, &state)?;
        let cls_rep = emitter.eg.classes_ref()[src_cls.0 as usize].rep_node;
        ext_rep_nodes[i] = cls_rep;
        let rep_tid = emitter.term_of(cls_rep)?;
        let mut chain = Vec::new();
        if let Some(s) = emitter.emit_node_path_ensuring(cls_rep, chosen)? {
            chain.push(s);
        }
        if let Some(s) = chosen_to_ext {
            chain.push(s);
        }
        ext_rep_proofs[i] = emitter.chain_steps(rep_tid, ext_tid, &chain)?;
    }

    let init_node = emitter.eg.classes_ref()[initial_root_class.0 as usize].rep_node;
    let init_tid = emitter.term_of(init_node)?;
    let fin_tid = ext_tids[root_idx];
    let mut final_chain = Vec::new();
    if let Some(s) = emitter.emit_node_path_ensuring(init_node, ext_rep_nodes[root_idx])? {
        final_chain.push(s);
    }
    if let Some(s) = ext_rep_proofs[root_idx] {
        final_chain.push(s);
    }
    let root_step = emitter.chain_steps(init_tid, fin_tid, &final_chain)?;
    emitter.ensure_final_endpoint(init_tid, fin_tid, root_step)?;
    Ok((init_tid, fin_tid))
}

fn extracted_to_cert(node: &ExtractedNode, ext_tids: &[CertTermId]) -> CertNode {
    match node {
        ExtractedNode::Var(v) => CertNode::Var(*v),
        ExtractedNode::ConstInt(v) => CertNode::ConstInt(v.clone()),
        ExtractedNode::ConstRat(r) => CertNode::ConstRat(r.clone()),
        ExtractedNode::ConstF64(f) => CertNode::ConstF64(*f),
        ExtractedNode::ConstF32(f) => CertNode::ConstF32(*f),
        ExtractedNode::ConstBool(b) => CertNode::ConstBool(*b),
        ExtractedNode::Unary(op, a) => CertNode::Unary(unary_to_cert(*op), ext_tids[a.0 as usize]),
        ExtractedNode::Binary(op, a, b) => CertNode::Binary(
            bin_to_cert(*op),
            ext_tids[a.0 as usize],
            ext_tids[b.0 as usize],
        ),
        ExtractedNode::AcMulti(op, args) => CertNode::AcMulti(
            ac_to_cert(*op),
            args.iter().map(|c| ext_tids[c.0 as usize]).collect(),
        ),
        ExtractedNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => CertNode::CtSelect {
            cond: ext_tids[cond.0 as usize],
            then_val: ext_tids[then_val.0 as usize],
            else_val: ext_tids[else_val.0 as usize],
        },
        ExtractedNode::Op { tag, args } => CertNode::Op {
            tag: *tag,
            args: args.iter().map(|c| ext_tids[c.0 as usize]).collect(),
        },
    }
}

fn locate_extracted_enode(
    eg: &EGraph,
    src_cls: EClassId,
    ext_node: &ExtractedNode,
    source_classes: &[EClassId],
) -> Option<ENodeId> {
    let uf = eg.uf_ref();
    let resolve = |e_id: super::super::extract::ExtractedId| {
        EClassId(uf.find_immutable(source_classes[e_id.0 as usize].0))
    };
    let mut target = match ext_node {
        ExtractedNode::Var(v) => ENode::Var(*v),
        ExtractedNode::ConstInt(v) => ENode::ConstInt(v.clone()),
        ExtractedNode::ConstRat(r) => ENode::ConstRat(r.clone()),
        ExtractedNode::ConstF64(f) => ENode::ConstF64(*f),
        ExtractedNode::ConstF32(f) => ENode::ConstF32(*f),
        ExtractedNode::ConstBool(b) => ENode::ConstBool(*b),
        ExtractedNode::Unary(op, a) => ENode::Unary(*op, resolve(*a)),
        ExtractedNode::Binary(op, a, b) => ENode::Binary(*op, resolve(*a), resolve(*b)),
        ExtractedNode::AcMulti(op, args) => {
            ENode::AcMulti(*op, args.iter().map(|&c| resolve(c)).collect())
        }
        ExtractedNode::CtSelect {
            cond,
            then_val,
            else_val,
        } => ENode::CtSelect {
            cond: resolve(*cond),
            then_val: resolve(*then_val),
            else_val: resolve(*else_val),
        },
        ExtractedNode::Op { tag, args } => ENode::Op {
            tag: *tag,
            args: args.iter().map(|&c| resolve(c)).collect(),
        },
    };
    target.canonicalize_with(|c| EClassId(uf.find_immutable(c.0)));
    eg.classes_ref()[src_cls.0 as usize]
        .nodes
        .iter()
        .find(|&&nid| eg.node(nid).ok().as_ref() == Some(&target))
        .copied()
}

fn prove_chosen_to_extracted(
    emitter: &mut CertEmitter<'_>,
    chosen: ENodeId,
    ext_node: &ExtractedNode,
    ext_tid: CertTermId,
    state: &ExtractedState<'_>,
) -> Result<Option<u32>, CertEmitError> {
    let chosen_tid = emitter.term_of(chosen)?;
    if chosen_tid == ext_tid {
        return Ok(None);
    }
    let raw = emitter.eg.raw_nodes[chosen.0 as usize].clone();
    let mut ext_children = Vec::new();
    ext_node.for_each_child(|c| ext_children.push(c.0 as usize));

    if let ENode::AcMulti(op, raw_args) = &raw {
        return prove_ac_chosen_to_extracted(
            emitter,
            chosen_tid,
            *op,
            raw_args,
            &ext_children,
            ext_tid,
            state,
        );
    }

    let mut raw_reps = Vec::with_capacity(raw.arity());
    let classes = emitter.eg.classes_ref();
    raw.for_each_child(|c| raw_reps.push(classes[c.0 as usize].rep_node));

    let mut child_proofs = Vec::with_capacity(raw_reps.len());
    for (&raw_rep, &ec) in raw_reps.iter().zip(ext_children.iter()) {
        let cp = bridge_child_to_extracted(
            emitter,
            raw_rep,
            state.rep_nodes[ec],
            state.tids[ec],
            state.rep_proofs[ec],
        )?;
        child_proofs.push(cp);
    }
    Ok(Some(emitter.push_step(
        chosen_tid,
        ext_tid,
        CertJustification::Congruence { child_proofs },
    )?))
}

fn prove_ac_chosen_to_extracted(
    emitter: &mut CertEmitter<'_>,
    chosen_tid: CertTermId,
    op: EAcOp,
    raw_args: &[EClassId],
    ext_children: &[usize],
    ext_tid: CertTermId,
    state: &ExtractedState<'_>,
) -> Result<Option<u32>, CertEmitError> {
    let pairs = align_ac_extracted_pairs(emitter.eg, raw_args, ext_children, state.rep_nodes)?;
    let mut aligned_tids = Vec::with_capacity(pairs.len());
    let mut child_proofs = Vec::with_capacity(pairs.len());
    for (raw_rep, ec) in pairs {
        aligned_tids.push(state.tids[ec]);
        let cp = bridge_child_to_extracted(
            emitter,
            raw_rep,
            state.rep_nodes[ec],
            state.tids[ec],
            state.rep_proofs[ec],
        )?;
        child_proofs.push(cp);
    }
    let mid_tid = emitter.intern(rebuild_cert_node_with_children(
        &ENode::AcMulti(op, raw_args.to_vec()),
        &aligned_tids,
    ))?;
    let mut chain = Vec::new();
    if chosen_tid != mid_tid {
        chain.push(emitter.push_step(
            chosen_tid,
            mid_tid,
            CertJustification::Congruence { child_proofs },
        )?);
    }
    if mid_tid != ext_tid {
        chain.push(emitter.push_step(
            mid_tid,
            ext_tid,
            CertJustification::AcCanonicalize { forward: true },
        )?);
    }
    emitter.chain_steps(chosen_tid, ext_tid, &chain)
}

fn align_ac_extracted_pairs(
    eg: &EGraph,
    raw_args: &[EClassId],
    ext_children: &[usize],
    rep_nodes: &[ENodeId],
) -> Result<Vec<(ENodeId, usize)>, CertEmitError> {
    let uf = eg.uf_ref();
    let classes = eg.classes_ref();
    let mut by_leader: zed_hash::FastHashMap<u32, Vec<usize>> = zed_hash::FastHashMap::default();
    by_leader.reserve(ext_children.len());
    for &ec in ext_children.iter().rev() {
        let leader = uf.find_immutable(eg.node_class[rep_nodes[ec].0 as usize].0);
        by_leader.entry(leader).or_default().push(ec);
    }
    let mut pairs = Vec::with_capacity(raw_args.len());
    for &rc in raw_args {
        let r_leader = uf.find_immutable(rc.0);
        let ec = by_leader
            .get_mut(&r_leader)
            .and_then(Vec::pop)
            .ok_or(CertEmitError::NotEquivalent)?;
        pairs.push((classes[rc.0 as usize].rep_node, ec));
    }
    Ok(pairs)
}

fn bridge_child_to_extracted(
    emitter: &mut CertEmitter<'_>,
    raw_rep: ENodeId,
    ext_rep_node: ENodeId,
    ext_child_tid: CertTermId,
    ext_child_proof: Option<u32>,
) -> Result<u32, CertEmitError> {
    let raw_rep_tid = emitter.term_of(raw_rep)?;
    let mut sub = Vec::new();
    if let Some(s) = emitter.emit_node_path_ensuring(raw_rep, ext_rep_node)? {
        sub.push(s);
    }
    if let Some(s) = ext_child_proof {
        sub.push(s);
    }
    Ok(emitter
        .chain_steps(raw_rep_tid, ext_child_tid, &sub)?
        .unwrap_or(SELF_EQUAL_STEP))
}
