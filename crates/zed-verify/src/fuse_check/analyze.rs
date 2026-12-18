//! Independent `O(V + E)` counted-loop and High-ZIR certificate node analyzer.

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_zir::{EdgeFact, NodeId, NodeKind, NodeRemapInfo, Region, RegionId, ValueId, ZirModule};

use crate::cert::BuilderKind;

use super::analyze_high::analyze_high_node;
use super::analyze_loop::{
    body_uses_idx_outside_skip, match_induction_step, match_len_positive_guard, match_source_read,
};
use super::guards::{
    check_region_fuse_safe, const_i64_val, first_impure_node, proved_positive_int,
};
use super::index::{VerifyIndex, gamma_brs, node_ins, node_outs};
use super::prune::{unwrap_non_atom_guards, validate_guarded_branches, value_outside_regions};
use super::roles::classify_loop_role;
use super::roles_ext::MergerOrderKind;
use super::{FuseCheckContext, FuseCheckError};

pub(crate) struct FilterMapShape {
    pub(crate) gamma_node: NodeId,
    pub(crate) pred: ValueId,
    pub(crate) keep_branch: RegionId,
    pub(crate) invert_pred: bool,
    pub(crate) push_node: NodeId,
    pub(crate) yielded: ValueId,
}

pub(crate) struct FlatMapShape {
    pub(crate) inner_outer: NodeId,
    pub(crate) inner_cond_node: NodeId,
    pub(crate) inner_len_node: Option<NodeId>,
    pub(crate) inner_body: RegionId,
    pub(crate) sub_seq: ValueId,
    pub(crate) sub_is_range: bool,
    pub(crate) inner_elem_get: NodeId,
    pub(crate) inner_idx_param: ValueId,
    pub(crate) inner_acc_param: ValueId,
    pub(crate) inner_elem_val: ValueId,
    pub(crate) inner_yielded: ValueId,
    pub(crate) inner_skip_nodes: Vec<NodeId>,
}

pub(crate) enum AppShape {
    Map { push_node: NodeId, yielded: ValueId },
    FilterMap(FilterMapShape),
    FlatMap(Box<FlatMapShape>),
}

pub(crate) enum LoopRole {
    Appender {
        shape: AppShape,
        preserves_unique: bool,
    },
    Merger {
        order: MergerOrderKind,
    },
    DictMerger {
        preserves_unique: bool,
    },
    GroupMerger {
        preserves_unique: bool,
    },
    VecMerger {
        preserves_unique: bool,
    },
}

impl LoopRole {
    pub(crate) const fn builder_kind(&self) -> BuilderKind {
        match self {
            Self::Appender { .. } => BuilderKind::Appender,
            Self::Merger { .. } => BuilderKind::Merger,
            Self::DictMerger { .. } => BuilderKind::DictMerger,
            Self::GroupMerger { .. } => BuilderKind::GroupMerger,
            Self::VecMerger { .. } => BuilderKind::VecMerger,
        }
    }

    pub(crate) const fn preserves_unique_reuse(&self) -> bool {
        match self {
            Self::Appender {
                preserves_unique, ..
            }
            | Self::DictMerger { preserves_unique }
            | Self::GroupMerger { preserves_unique }
            | Self::VecMerger { preserves_unique } => *preserves_unique,
            Self::Merger { .. } => false,
        }
    }
}

pub(crate) struct CountedLoop {
    pub(crate) region: RegionId,
    pub(crate) outer_node: NodeId,
    pub(crate) pos_in_region: usize,
    pub(crate) theta_body: RegionId,
    pub(crate) src: ValueId,
    pub(crate) len_val: ValueId,
    pub(crate) guard_val: Option<ValueId>,
    pub(crate) is_guarded: bool,
    pub(crate) elem_val: ValueId,
    pub(crate) uses_idx_in_body: bool,
    pub(crate) skip_nodes: Vec<NodeId>,
    pub(crate) acc_params: Vec<ValueId>,
    pub(crate) acc_inits: Vec<ValueId>,
    pub(crate) acc_nexts: Vec<ValueId>,
    pub(crate) acc_facts: Vec<EdgeFact>,
    pub(crate) out_vals: Vec<ValueId>,
    pub(crate) src_internal_uses: u32,
    pub(crate) role: LoopRole,
}

pub(crate) enum HighOp {
    Reindex {
        src: ValueId,
        key_fn: ValueId,
        val_fn: Option<ValueId>,
        info: NodeRemapInfo,
    },
    Discard {
        src: ValueId,
        pred_fn: ValueId,
        pred_arity: usize,
    },
    WhereMap {
        src: ValueId,
        map_fn: ValueId,
        map_arity: usize,
        skip_sym: SymId,
    },
    Group {
        src: ValueId,
        key_fn: ValueId,
        key_arity: usize,
    },
    PrefixScan {
        src: ValueId,
        step_fn: ValueId,
        init: ValueId,
        exclusive: bool,
    },
}

impl HighOp {
    pub(crate) const fn consumer_builder_kind(&self) -> Option<BuilderKind> {
        match self {
            Self::Reindex { .. } | Self::Discard { .. } => Some(BuilderKind::Appender),
            Self::PrefixScan { .. } => Some(BuilderKind::Merger),
            Self::Group { .. } => Some(BuilderKind::GroupMerger),
            Self::WhereMap { .. } => None,
        }
    }

    pub(crate) const fn src(&self) -> ValueId {
        match self {
            Self::Reindex { src, .. }
            | Self::Discard { src, .. }
            | Self::WhereMap { src, .. }
            | Self::Group { src, .. }
            | Self::PrefixScan { src, .. } => *src,
        }
    }
}

pub(crate) struct HighNode {
    pub(crate) region: RegionId,
    pub(crate) node: NodeId,
    pub(crate) pos_in_region: usize,
    pub(crate) out_val: ValueId,
    pub(crate) out_fact: EdgeFact,
    pub(crate) op: HighOp,
}

pub(crate) enum AnalyzedNode {
    Loop(Box<CountedLoop>),
    High(Box<HighNode>),
}

/// Independently classifies a certificate-referenced node `nid` as a fuse-safe
/// counted loop or High-ZIR combinator, surfacing typed soundness errors on rejection.
pub(crate) fn analyze_cert_node(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    ctx: &FuseCheckContext,
    nid: NodeId,
    step_idx: usize,
) -> Result<AnalyzedNode, FuseCheckError> {
    if let Some(imp) = first_impure_node(module, nid) {
        return Err(FuseCheckError::ImpureBarrier { node: imp });
    }
    let Some(node) = module.nodes.get(nid) else {
        return Err(FuseCheckError::NodeOutOfBounds {
            node: nid.0,
            count: module.nodes.len(),
        });
    };
    let rid = node.region;
    let pos = idx.node_pos[nid.index()];
    match node.kind {
        NodeKind::Gamma { branches } => {
            let cl =
                analyze_guarded_loop(module, idx, interner, rid, nid, pos, branches, step_idx)?;
            Ok(AnalyzedNode::Loop(Box::new(cl)))
        }
        NodeKind::Theta { body } => {
            let site = ThetaSite {
                rid,
                outer_node: nid,
                pos,
                theta_nid: nid,
                body,
                expected_len: None,
                len_param: None,
                guard_val: None,
                override_outs: None,
            };
            let cl = analyze_theta_core(module, idx, interner, site, step_idx)?;
            if !proved_positive_int(module, idx, cl.len_val) {
                return Err(FuseCheckError::ReplayMismatch {
                    step: step_idx,
                    reason: "bare unguarded Theta requires statically proved len >= 1",
                });
            }
            Ok(AnalyzedNode::Loop(Box::new(cl)))
        }
        NodeKind::Prim(op) => {
            let hn = analyze_high_node(module, idx, ctx, rid, nid, pos, op, step_idx)?;
            Ok(AnalyzedNode::High(Box::new(hn)))
        }
        _ => Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "certificate references a node that is neither a counted loop nor a fusible High-ZIR op",
        }),
    }
}

struct ThetaSite {
    rid: RegionId,
    outer_node: NodeId,
    pos: usize,
    theta_nid: NodeId,
    body: RegionId,
    expected_len: Option<ValueId>,
    len_param: Option<ValueId>,
    guard_val: Option<ValueId>,
    override_outs: Option<Vec<ValueId>>,
}

pub(crate) fn replay_err(step: usize, reason: &'static str) -> FuseCheckError {
    FuseCheckError::ReplayMismatch { step, reason }
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded loop analyzer validates Gamma guard, empty/loop branches, and inner Theta"
)]
fn analyze_guarded_loop(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    rid: RegionId,
    gamma_nid: NodeId,
    pos: usize,
    branches: zed_zir::IdSpan,
    step_idx: usize,
) -> Result<CountedLoop, FuseCheckError> {
    let unwrapped = unwrap_non_atom_guards(module, idx, gamma_nid, branches);
    let brs = gamma_brs(module, unwrapped.inner_branches);
    let g_in = node_ins(module, unwrapped.inner_gamma);
    if brs.len() != 2 || !(g_in.len() == 1 || g_in.len() == 2) {
        return Err(replay_err(
            step_idx,
            "guarded loop Gamma must have 2 branches and 1-2 inputs",
        ));
    }
    let g_outs = node_outs(module, gamma_nid).to_vec();
    let Some(cond_nid) = idx.producer(g_in[0]) else {
        return Err(replay_err(
            step_idx,
            "guarded loop selector is not a node output",
        ));
    };
    let Some(expected_len) = match_len_positive_guard(module, idx, cond_nid) else {
        return Err(replay_err(step_idx, "missing 0 < len loop guard"));
    };
    let (empty_br, theta_nid, theta_body, len_param) =
        validate_guarded_branches(module, brs, g_in, &g_outs, expected_len, step_idx)?;
    let site = ThetaSite {
        rid,
        outer_node: gamma_nid,
        pos,
        theta_nid,
        body: theta_body,
        expected_len: Some(expected_len),
        len_param,
        guard_val: Some(g_in[0]),
        override_outs: Some(g_outs),
    };
    let mut cl = analyze_theta_core(module, idx, interner, site, step_idx)?;
    if empty_br.results.as_slice() != cl.acc_inits.as_slice()
        || !cl
            .acc_inits
            .iter()
            .all(|&v| value_outside_regions(module, v, &unwrapped.unwrapped_regions))
    {
        return Err(replay_err(
            step_idx,
            "empty branch results do not match Theta initial accumulators",
        ));
    }
    for (v, ret_v) in unwrapped.checked_vals {
        if v == cl.src {
            cl.src_internal_uses += 1 + u32::from(ret_v);
        }
    }
    Ok(cl)
}

fn validate_theta_header<'a>(
    module: &'a ZirModule,
    idx: &VerifyIndex,
    site: &ThetaSite,
    step_idx: usize,
) -> Result<(&'a [ValueId], &'a [ValueId], &'a zed_zir::Region), FuseCheckError> {
    let t_in = node_ins(module, site.theta_nid);
    let t_out = node_outs(module, site.theta_nid);
    let Some(reg) = module.regions.get(site.body) else {
        return Err(replay_err(step_idx, "missing Theta body region"));
    };
    if t_in.len() < 2
        || reg.params.len() != t_in.len()
        || reg.results.len() != t_in.len() + 1
        || const_i64_val(module, idx, t_in[0]) != Some(0)
    {
        return Err(replay_err(
            step_idx,
            "Theta header is not a zero-initialized counted loop",
        ));
    }
    Ok((t_in, t_out, reg))
}

fn analyze_theta_core(
    module: &ZirModule,
    idx: &VerifyIndex,
    interner: &Interner,
    site: ThetaSite,
    step_idx: usize,
) -> Result<CountedLoop, FuseCheckError> {
    let (t_in, t_out, reg) = validate_theta_header(module, idx, &site, step_idx)?;
    let (len_val, src, elem_get_nid, elem_val, src_internal_uses, skip_nodes) =
        extract_theta_induction_and_source(module, idx, &site, reg, step_idx)?;
    let is_guarded = site.expected_len.is_some();
    let (acc_params, acc_inits, acc_nexts) = (
        reg.params[1..].to_vec(),
        t_in[1..].to_vec(),
        reg.results[2..].to_vec(),
    );
    let out_vals = site.override_outs.unwrap_or_else(|| t_out[1..].to_vec());
    let (role, mut allowed_prims, allowed_else, allow_inner) = classify_loop_role(
        module,
        idx,
        interner,
        site.outer_node,
        site.body,
        is_guarded,
        &acc_params,
        &acc_inits,
        &acc_nexts,
    )?;
    allowed_prims.push(elem_get_nid);
    check_region_fuse_safe(
        module,
        idx,
        site.body,
        &allowed_prims,
        &allowed_else,
        allow_inner,
        step_idx,
    )?;
    let acc_facts = out_vals
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let uses_idx_in_body =
        body_uses_idx_outside_skip(module, site.body, reg.params[0], &skip_nodes);
    Ok(CountedLoop {
        region: site.rid,
        outer_node: site.outer_node,
        pos_in_region: site.pos,
        theta_body: site.body,
        src,
        len_val,
        guard_val: site.guard_val,
        is_guarded,
        elem_val,
        uses_idx_in_body,
        skip_nodes,
        acc_params,
        acc_inits,
        acc_nexts,
        acc_facts,
        out_vals,
        src_internal_uses,
        role,
    })
}

type InductionParts = (ValueId, ValueId, NodeId, ValueId, u32, Vec<NodeId>);

fn extract_theta_induction_and_source(
    module: &ZirModule,
    idx: &VerifyIndex,
    site: &ThetaSite,
    reg: &Region,
    step_idx: usize,
) -> Result<InductionParts, FuseCheckError> {
    let idx_param = reg.params[0];
    let Some((next_i_nid, one_nid, cont_nid, bound_val)) =
        match_induction_step(module, idx, site.body, reg, idx_param)
    else {
        return Err(replay_err(
            step_idx,
            "Theta induction step is not i + 1 < len",
        ));
    };
    let len_val = if let Some(exp) = site.expected_len {
        if bound_val != exp && site.len_param != Some(bound_val) {
            return Err(replay_err(
                step_idx,
                "Theta bound does not match empty-guard length",
            ));
        }
        exp
    } else {
        bound_val
    };
    let Some((src, elem_get_nid, elem_val, _, src_internal_uses)) =
        match_source_read(module, idx, site.body, reg, idx_param, len_val)
    else {
        return Err(replay_err(
            step_idx,
            "Theta body lacks single loop-invariant source read",
        ));
    };
    let mut skip_nodes = vec![elem_get_nid, next_i_nid, cont_nid];
    skip_nodes.extend(one_nid);
    Ok((
        len_val,
        src,
        elem_get_nid,
        elem_val,
        src_internal_uses,
        skip_nodes,
    ))
}
