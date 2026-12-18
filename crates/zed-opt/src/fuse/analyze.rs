//! `O(V + E)` RVSDG producer/consumer analysis for Weld builder loop fusion.
//!
//! Recognizes counted `Theta` loops (empty-guarded by `Gamma`, or bare `Theta`
//! with statically proved `len >= 1`) across all 5 Weld [`BuilderKind`]s and
//! High-ZIR morphism/scan combinators (`Reindex`, `Discard`, `Group`, `PrefixScan`).

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_verify::BuilderKind;
use zed_zir::{EdgeFact, NodeId, NodeKind, NodeRemapInfo, RegionId, ValueId, ZirModule};

use crate::fold_plan::{Determinism, FoldPlan};
use crate::laws::index::ModuleIndex;

use super::FuseConfig;
use super::analyze_high::try_analyze_high_node;
use super::analyze_loop::{
    body_uses_idx_outside_skip, find_sole_theta_in_region, gamma_brs, match_induction_step,
    match_len_positive_guard, match_source_read, node_ins, node_outs,
};
use super::analyze_roles::classify_loop_role;
use super::guards::{const_i64_val, proved_positive_int, region_is_fuse_safe};
use super::prune::{unwrap_non_atom_guards, value_outside_regions};

/// Structural descriptor of a `FilterMap` [`AppShape`] stage.
pub(crate) struct FilterMapShape {
    pub(crate) gamma_node: NodeId,
    pub(crate) pred: ValueId,
    pub(crate) keep_branch: RegionId,
    pub(crate) invert_pred: bool,
    pub(crate) push_node: NodeId,
    pub(crate) yielded: ValueId,
}

/// Structural descriptor of a `FlatMap` [`AppShape`] stage.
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

/// Structural shape of an [`BuilderKind::Appender`] producer/consumer `Theta` loop.
pub(crate) enum AppShape {
    /// Unconditional `ArrayPush(acc, yielded)`.
    Map { push_node: NodeId, yielded: ValueId },
    /// Conditional `Gamma(pred, [unchanged, ArrayPush(acc, yielded)])`.
    FilterMap(FilterMapShape),
    /// Nested inner counted `Theta` pushing elements from `sub_seq` into `acc`.
    FlatMap(Box<FlatMapShape>),
}

/// Classified Weld builder role of a counted `Theta` loop.
pub(crate) enum LoopRole {
    Appender {
        shape: AppShape,
        preserves_unique: bool,
    },
    Merger {
        fold_plans: Vec<FoldPlan>,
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

    pub(crate) fn fold_plans(&self) -> Vec<FoldPlan> {
        match self {
            Self::Merger { fold_plans } => fold_plans.clone(),
            _ => Vec::new(),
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

    /// Returns `true` iff this consumer's semantics are invariant under arbitrary
    /// input element permutation (safe to consume key-reordering `HighReindex`).
    pub(crate) fn is_order_independent(&self, acc_count: usize, config: &FuseConfig) -> bool {
        let Self::Merger { fold_plans } = self else {
            return false;
        };
        if fold_plans.len() != acc_count || fold_plans.is_empty() {
            return false;
        }
        fold_plans.iter().all(|fp| {
            let p = fp.spec.props;
            p.commutative
                && ((p.associative && p.exact)
                    || config.determinism == Determinism::Nondeterministic)
        })
    }
}

/// Validated, fuse-safe counted loop iterating `0..len(src)` in region `region`.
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

/// High-ZIR fusible morphism or scan primitive node (`Reindex`, `Discard`, `Group`, `PrefixScan`).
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

/// One recognized High-ZIR fusible node.
pub(crate) struct HighNode {
    pub(crate) region: RegionId,
    pub(crate) node: NodeId,
    pub(crate) out_val: ValueId,
    pub(crate) out_fact: EdgeFact,
    pub(crate) op: HighOp,
}

/// Single-pass `O(V + E)` fusion analysis view of a [`ZirModule`].
pub(crate) struct ModuleFuseView {
    pub(crate) loops: Vec<CountedLoop>,
    pub(crate) high_nodes: Vec<HighNode>,
    pub(crate) loop_by_out: Vec<Option<usize>>,
    pub(crate) high_by_out: Vec<Option<usize>>,
}

impl ModuleFuseView {
    /// Scans `module` once in `O(V + E)` to index all fuse-safe counted loops
    /// and High-ZIR morphism/scan combinators.
    pub(crate) fn build(
        module: &ZirModule,
        idx: &ModuleIndex,
        interner: &Interner,
        config: &FuseConfig,
    ) -> Self {
        let mut loops = Vec::new();
        let mut high_nodes = Vec::new();
        let mut loop_by_out = vec![None; module.values.len()];
        let mut high_by_out = vec![None; module.values.len()];

        for (rid, reg) in module.regions.iter_enumerated() {
            if idx.is_cryptosafe_region(rid) {
                continue;
            }
            for (pos, &nid) in reg.nodes.iter().enumerate() {
                if let Some(cl) =
                    try_analyze_counted_loop(module, idx, interner, config, rid, nid, pos)
                {
                    let li = loops.len();
                    for &ov in &cl.out_vals {
                        if let Some(slot) = loop_by_out.get_mut(ov.index()) {
                            *slot = Some(li);
                        }
                    }
                    loops.push(cl);
                } else if let Some(hn) = try_analyze_high_node(module, idx, config, rid, nid) {
                    let hi = high_nodes.len();
                    if let Some(slot) = high_by_out.get_mut(hn.out_val.index()) {
                        *slot = Some(hi);
                    }
                    high_nodes.push(hn);
                }
            }
        }
        Self {
            loops,
            high_nodes,
            loop_by_out,
            high_by_out,
        }
    }

    pub(crate) fn loop_for_val(&self, vid: ValueId) -> Option<&CountedLoop> {
        self.loop_by_out
            .get(vid.index())
            .copied()
            .flatten()
            .and_then(|i| self.loops.get(i))
    }

    pub(crate) fn high_for_val(&self, vid: ValueId) -> Option<&HighNode> {
        self.high_by_out
            .get(vid.index())
            .copied()
            .flatten()
            .and_then(|i| self.high_nodes.get(i))
    }
}

fn try_analyze_counted_loop(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &FuseConfig,
    rid: RegionId,
    nid: NodeId,
    pos: usize,
) -> Option<CountedLoop> {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Gamma { branches }) => {
            analyze_guarded_loop(module, idx, interner, config, rid, nid, pos, branches)
        }
        Some(NodeKind::Theta { body }) => {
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
            let cl = analyze_theta_core(module, idx, interner, config, site)?;
            // Bare do-while Theta traps with `#outOfBounds` on empty inputs; only
            // accept it when `len_val >= 1` is statically proved.
            proved_positive_int(module, idx, cl.len_val).then_some(cl)
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded loop analyzer validates Gamma branches, length guard, and inner Theta"
)]
fn analyze_guarded_loop(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &FuseConfig,
    rid: RegionId,
    gamma_nid: NodeId,
    pos: usize,
    branches: zed_zir::IdSpan,
) -> Option<CountedLoop> {
    let unwrapped = unwrap_non_atom_guards(module, idx, gamma_nid, branches);
    let brs = gamma_brs(module, unwrapped.inner_branches);
    let g_in = node_ins(module, unwrapped.inner_gamma);
    if brs.len() != 2 || !(g_in.len() == 1 || g_in.len() == 2) {
        return None;
    }
    let g_outs = node_outs(module, gamma_nid).to_vec();
    let cond_nid = idx.producer(g_in[0])?;
    let expected_len = match_len_positive_guard(module, idx, cond_nid)?;
    let (empty_br, loop_br) = (module.regions.get(brs[0])?, module.regions.get(brs[1])?);
    let len_param = if g_in.len() == 2 {
        if g_in[1] != expected_len || empty_br.params.len() != 1 || loop_br.params.len() != 1 {
            return None;
        }
        Some(loop_br.params[0])
    } else {
        if !empty_br.params.is_empty() || !loop_br.params.is_empty() {
            return None;
        }
        None
    };
    if empty_br.results.len() != g_outs.len()
        || loop_br.results.len() != g_outs.len()
        || !empty_br
            .nodes
            .iter()
            .all(|&n| matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)))
    {
        return None;
    }
    let (theta_nid, theta_body) = find_sole_theta_in_region(module, loop_br)?;
    let t_outs = node_outs(module, theta_nid);
    if t_outs.len() != g_outs.len() + 1 || loop_br.results.as_slice() != &t_outs[1..] {
        return None;
    }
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
    let mut cl = analyze_theta_core(module, idx, interner, config, site)?;
    if empty_br.results.as_slice() != cl.acc_inits.as_slice()
        || !cl
            .acc_inits
            .iter()
            .all(|&v| value_outside_regions(module, v, &unwrapped.unwrapped_regions))
    {
        return None;
    }
    for (v, ret_v) in unwrapped.checked_vals {
        if v == cl.src {
            cl.src_internal_uses += 1 + u32::from(ret_v);
        }
    }
    Some(cl)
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

fn validate_theta_header<'a>(
    module: &'a ZirModule,
    idx: &ModuleIndex,
    site: &ThetaSite,
) -> Option<(&'a [ValueId], &'a [ValueId], &'a zed_zir::Region)> {
    let t_in = node_ins(module, site.theta_nid);
    let t_out = node_outs(module, site.theta_nid);
    let reg = module.regions.get(site.body)?;
    (t_in.len() >= 2
        && reg.params.len() == t_in.len()
        && reg.results.len() == t_in.len() + 1
        && const_i64_val(module, idx, t_in[0]) == Some(0))
    .then_some((t_in, t_out, reg))
}

fn analyze_theta_core(
    module: &ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &FuseConfig,
    site: ThetaSite,
) -> Option<CountedLoop> {
    let (t_in, t_out, reg) = validate_theta_header(module, idx, &site)?;
    let idx_param = reg.params[0];
    let (next_i_nid, one_nid, cont_nid, bound_val) =
        match_induction_step(module, idx, site.body, reg, idx_param)?;
    let len_val = if let Some(exp) = site.expected_len {
        if bound_val != exp && site.len_param != Some(bound_val) {
            return None;
        }
        exp
    } else {
        bound_val
    };
    let (src, elem_get_nid, elem_val, _is_range, src_internal_uses) =
        match_source_read(module, idx, site.body, reg, idx_param, len_val)?;

    let mut skip_nodes = vec![elem_get_nid, next_i_nid, cont_nid];
    skip_nodes.extend(one_nid);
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
        config,
        site.body,
        is_guarded,
        &acc_params,
        &acc_inits,
        &acc_nexts,
    )?;
    allowed_prims.push(elem_get_nid);
    if !region_is_fuse_safe(
        module,
        idx,
        site.body,
        &allowed_prims,
        &allowed_else,
        allow_inner,
    ) {
        return None;
    }
    let acc_facts = out_vals
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let uses_idx_in_body = body_uses_idx_outside_skip(module, site.body, idx_param, &skip_nodes);
    Some(CountedLoop {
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
