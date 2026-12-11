//! Strictly iterative `O(V + E)` reverse-mode VJP & gradient driver, shared
//! state structures, and worklist scheduler.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;

use crate::ad_jvp::analyze::{
    analyze_kink_propagation, check_no_state_tokens, collect_target_funcs, for_each_child_region,
};
use crate::ad_jvp::emit::JvpBuilder;
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::validate::validate_module;

use super::cotan::cotan_type_for;
use super::ctrl_clone::{
    clone_region_verbatim, collect_direct_helper_callees, validate_gradient_returns,
};
use super::ctrl_predecl::{
    predeclare_fwd_pb_helpers, predeclare_primal_clones, predeclare_top_funcs,
};
use super::ctrl_region::{translate_flat_top, translate_fwd_with_pullback};
use super::lift_outer::lift_lexical_outer_refs;
use super::theta::{has_discrete_theta, translate_theta_discrete_fwd, translate_theta_linear_body};
use super::theta_revolve::RevolveZirHelpers;
use super::theta_step::{translate_theta_primal_step, translate_theta_vjp_step};
use super::{JvpMathCatalog, JvpMathOp, VjpConfig, VjpError, VjpResult, VjpStats, VjpTapePolicy};

#[derive(Clone)]
pub(crate) enum ThetaRevInfo {
    Discrete,
    Linear {
        state_ty: ZirType,
        step_vjp_fid: FuncId,
    },
    Checkpointed {
        max_slots: usize,
        state_ty: ZirType,
        step_primal_fid: FuncId,
        step_vjp_fid: FuncId,
    },
}

pub(crate) enum ThetaJob {
    LinearBody {
        orig_rid: RegionId,
        dst_rid: RegionId,
        dst_params: Vec<ValueId>,
        state_vjp_tys: Vec<ZirType>,
    },
    PrimalStep {
        orig_rid: RegionId,
        dst_rid: RegionId,
        packed_param: ValueId,
        state_orig_tys: Vec<ZirType>,
        state_vjp_tys: Vec<ZirType>,
    },
    DiscreteFwd {
        orig_rid: RegionId,
        dst_rid: RegionId,
        dst_params: Vec<ValueId>,
    },
    VjpStep {
        orig_rid: RegionId,
        dst_rid: RegionId,
        s_packed_param: ValueId,
        bar_packed_param: ValueId,
        state_orig_tys: Vec<ZirType>,
        state_vjp_tys: Vec<ZirType>,
    },
}

pub(crate) enum RegionJob {
    FlatTop {
        orig_rid: RegionId,
        dst_rid: RegionId,
        dst_params: Vec<ValueId>,
        is_gradient: bool,
    },
    FwdWithPullback {
        orig_rid: RegionId,
        dst_rid: RegionId,
        dst_params: Vec<ValueId>,
        param_offset: usize,
        pack_result_tuple: bool,
        pb_in_tys: Vec<ZirType>,
        pb_out_tys: Vec<ZirType>,
    },
    Theta(ThetaJob),
    Verbatim {
        orig_rid: RegionId,
        dst_rid: RegionId,
        dst_params: Vec<ValueId>,
        parent_map: FastHashMap<ValueId, ValueId>,
    },
}

/// Per-region forward-pass translation state.
pub(crate) struct FwdRegionState {
    pub(crate) dst_rid: RegionId,
    pub(crate) local_primals: FastHashMap<ValueId, ValueId>,
    pub(crate) node_pullbacks: FastHashMap<NodeId, ValueId>,
    pub(crate) local_cap_lambdas: FastHashMap<ValueId, Vec<ValueId>>,
}

impl FwdRegionState {
    pub(crate) fn new(dst_rid: RegionId) -> Self {
        Self {
            dst_rid,
            local_primals: FastHashMap::default(),
            node_pullbacks: FastHashMap::default(),
            local_cap_lambdas: FastHashMap::default(),
        }
    }

    pub(crate) fn primal(&self, orig: ValueId) -> ValueId {
        self.local_primals.get(&orig).copied().unwrap_or(ValueId(0))
    }

    pub(crate) fn record_primal(&mut self, st: &mut VjpState<'_>, orig: ValueId, dst: ValueId) {
        self.local_primals.insert(orig, dst);
        st.primal_values.insert(orig, dst);
    }
}

/// Remapped primal/pullback lookup context inside a reverse region.
pub(crate) struct RevCtx {
    pub(crate) rev_rid: RegionId,
    pub(crate) primal_map: FastHashMap<ValueId, ValueId>,
    pub(crate) pb_map: FastHashMap<NodeId, ValueId>,
}

impl RevCtx {
    pub(crate) fn primal(&self, orig: ValueId) -> ValueId {
        self.primal_map.get(&orig).copied().unwrap_or(ValueId(0))
    }

    pub(crate) fn pullback(&self, nid: NodeId) -> ValueId {
        self.pb_map.get(&nid).copied().unwrap_or(ValueId(0))
    }
}

/// Mutable state threaded through iterative reverse-mode VJP/gradient translation.
pub(crate) struct VjpState<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) config: &'a VjpConfig,
    pub(crate) builder: JvpBuilder,
    pub(crate) func_map: DenseMap<FuncId, FuncId>,
    pub(crate) fwd_pb_func_map: DenseMap<FuncId, FuncId>,
    pub(crate) primal_func_map: FastHashMap<FuncId, FuncId>,
    pub(crate) math_primal_clones: FastHashMap<JvpMathOp, FuncId>,
    pub(crate) primal_values: DenseMap<ValueId, ValueId>,
    pub(crate) cotangent_types: DenseMap<ValueId, ZirType>,
    pub(crate) theta_infos: FastHashMap<NodeId, ThetaRevInfo>,
    pub(crate) revolve_helpers: Option<RevolveZirHelpers>,
    pub(crate) slice_has_kinks: bool,
    pub(crate) worklist: Vec<RegionJob>,
    pub(crate) stats: VjpStats,
    next_helper_sym: u32,
}

impl<'a> VjpState<'a> {
    pub(crate) fn orig_ty(&self, v: ValueId) -> ZirType {
        self.src
            .edge_fact(v)
            .map_or(ZirType::Unknown, |f| f.ty.clone())
    }

    pub(crate) fn lookup_primal_math_func(&self, op: JvpMathOp) -> Option<FuncId> {
        self.math_primal_clones.get(&op).copied()
    }

    pub(crate) fn fresh_helper_sym(&mut self) -> SymId {
        let id = self.next_helper_sym;
        self.next_helper_sym = self.next_helper_sym.saturating_add(1);
        SymId(id)
    }
}

/// Shared entry point for `vjp_module`, `vjp_function`, `gradient_module`, `gradient_function`.
pub(crate) fn run_vjp(
    src: &ZirModule,
    root: Option<FuncId>,
    is_gradient: bool,
    config: &VjpConfig,
) -> Result<VjpResult, VjpError> {
    if let VjpTapePolicy::Checkpointed { max_slots: 0, .. } = config.tape_policy {
        return Err(VjpError::InvalidCheckpointBudget { max_slots: 0 });
    }
    validate_module(src)?;
    let jvp_cfg = config.as_jvp_config();
    let target_funcs = collect_target_funcs(src, root, &jvp_cfg);
    let mut lift_funcs: FastHashSet<FuncId> = target_funcs.iter().copied().collect();
    lift_funcs.extend(config.math.iter_funcs().map(|(f, _)| f));
    expand_transitive_direct_callees(src, &mut lift_funcs);
    let lifted_opt = lift_lexical_outer_refs(src, &lift_funcs)?;
    let eff_src = lifted_opt.as_ref().map_or(src, |l| &l.module);
    check_no_state_tokens(eff_src, root, &target_funcs, &jvp_cfg)?;
    if is_gradient {
        validate_gradient_returns(eff_src, root, &target_funcs, config)?;
    }
    let kink_info = analyze_kink_propagation(eff_src, root, &target_funcs, &jvp_cfg);
    let mut st = init_state(eff_src, config, kink_info.slice_has_kinks);
    let called_helpers = collect_direct_helper_callees(eff_src, &target_funcs, config);
    let need_helper_clones = matches!(config.tape_policy, VjpTapePolicy::Checkpointed { .. })
        || has_discrete_theta(eff_src, &target_funcs);

    predeclare_primal_clones(&mut st, &called_helpers, need_helper_clones);
    predeclare_fwd_pb_helpers(&mut st, &called_helpers);
    predeclare_top_funcs(&mut st, root, &target_funcs, is_gradient)?;
    drain_worklist(&mut st)?;

    if let Some(entry_orig) = root.or(eff_src.entry)
        && let Some(&vjp_entry) = st.func_map.get(entry_orig)
    {
        st.builder.set_entry(vjp_entry);
    }
    let mut res = finalize_vjp_result(st)?;
    if let Some(lifted) = lifted_opt {
        remap_lifted_vjp_maps(src, &lifted.orig_to_lifted, &mut res);
    }
    Ok(res)
}

fn expand_transitive_direct_callees(src: &ZirModule, funcs: &mut FastHashSet<FuncId>) {
    let mut queue: Vec<FuncId> = funcs.iter().copied().collect();
    let mut reg_stack: Vec<RegionId> = Vec::new();
    while let Some(fid) = queue.pop() {
        if let Some(fdef) = src.funcs.get(fid) {
            reg_stack.push(fdef.body);
        }
        while let Some(rid) = reg_stack.pop() {
            for &nid in src.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                let Some(kind) = src.nodes.get(nid).map(|n| n.kind) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = kind
                {
                    if funcs.insert(callee) {
                        queue.push(callee);
                    }
                } else {
                    for_each_child_region(src, kind, |ch| reg_stack.push(ch));
                }
            }
        }
    }
}

fn remap_lifted_vjp_maps(
    src: &ZirModule,
    orig_to_lifted: &DenseMap<ValueId, ValueId>,
    res: &mut VjpResult,
) {
    let mut primal_values = DenseMap::with_capacity(src.values.len());
    let mut cotangent_types = DenseMap::with_capacity(src.values.len());
    for (orig_v, &lv) in orig_to_lifted.iter() {
        if let Some(&pv) = res.primal_values.get(lv) {
            primal_values.insert(orig_v, pv);
        }
        let ct = res
            .cotangent_types
            .get(lv)
            .cloned()
            .unwrap_or(ZirType::Unknown);
        cotangent_types.insert(orig_v, ct);
    }
    res.primal_values = primal_values;
    res.cotangent_types = cotangent_types;
}

fn init_state<'a>(
    src: &'a ZirModule,
    config: &'a VjpConfig,
    slice_has_kinks: bool,
) -> VjpState<'a> {
    let max_sym = src
        .funcs
        .iter_enumerated()
        .map(|(_, f)| f.name.0)
        .max()
        .unwrap_or(0)
        .saturating_add(10_000);
    let mut cotangent_types = DenseMap::with_capacity(src.values.len());
    let nd = config.not_diff_atom();
    for (vid, _) in src.values.iter_enumerated() {
        let ty = src
            .edge_fact(vid)
            .map_or(ZirType::Unknown, |f| f.ty.clone());
        cotangent_types.insert(vid, cotan_type_for(&ty, slice_has_kinks, nd));
    }
    VjpState {
        src,
        config,
        builder: JvpBuilder::new(),
        func_map: DenseMap::with_capacity(src.funcs.len()),
        fwd_pb_func_map: DenseMap::with_capacity(src.funcs.len()),
        primal_func_map: FastHashMap::default(),
        math_primal_clones: FastHashMap::default(),
        primal_values: DenseMap::with_capacity(src.values.len()),
        cotangent_types,
        theta_infos: FastHashMap::default(),
        revolve_helpers: None,
        slice_has_kinks,
        worklist: Vec::new(),
        stats: VjpStats::default(),
        next_helper_sym: max_sym,
    }
}

fn drain_worklist(st: &mut VjpState<'_>) -> Result<(), VjpError> {
    while let Some(job) = st.worklist.pop() {
        dispatch_region_job(st, job)?;
    }
    Ok(())
}

fn dispatch_region_job(st: &mut VjpState<'_>, job: RegionJob) -> Result<(), VjpError> {
    match job {
        RegionJob::FlatTop {
            orig_rid,
            dst_rid,
            dst_params,
            is_gradient,
        } => {
            st.stats.regions_transformed += 1;
            translate_flat_top(st, orig_rid, dst_rid, &dst_params, is_gradient)
        }
        RegionJob::FwdWithPullback {
            orig_rid,
            dst_rid,
            dst_params,
            param_offset,
            pack_result_tuple,
            pb_in_tys,
            pb_out_tys,
        } => {
            st.stats.regions_transformed += 2;
            translate_fwd_with_pullback(
                st,
                orig_rid,
                dst_rid,
                &dst_params,
                param_offset,
                pack_result_tuple,
                &pb_in_tys,
                &pb_out_tys,
            )
        }
        RegionJob::Verbatim {
            orig_rid,
            dst_rid,
            dst_params,
            parent_map,
        } => clone_region_verbatim(st, orig_rid, dst_rid, &dst_params, parent_map),
        RegionJob::Theta(tj) => dispatch_theta_job(st, tj),
    }
}

fn dispatch_theta_job(st: &mut VjpState<'_>, job: ThetaJob) -> Result<(), VjpError> {
    st.stats.regions_transformed += 1;
    match job {
        ThetaJob::LinearBody {
            orig_rid,
            dst_rid,
            dst_params,
            state_vjp_tys,
        } => translate_theta_linear_body(st, orig_rid, dst_rid, &dst_params, &state_vjp_tys),
        ThetaJob::PrimalStep {
            orig_rid,
            dst_rid,
            packed_param,
            state_orig_tys,
            state_vjp_tys,
        } => translate_theta_primal_step(
            st,
            orig_rid,
            dst_rid,
            packed_param,
            &state_orig_tys,
            &state_vjp_tys,
        ),
        ThetaJob::DiscreteFwd {
            orig_rid,
            dst_rid,
            dst_params,
        } => translate_theta_discrete_fwd(st, orig_rid, dst_rid, &dst_params),
        ThetaJob::VjpStep {
            orig_rid,
            dst_rid,
            s_packed_param,
            bar_packed_param,
            state_orig_tys,
            state_vjp_tys,
        } => translate_theta_vjp_step(
            st,
            orig_rid,
            dst_rid,
            s_packed_param,
            bar_packed_param,
            &state_orig_tys,
            &state_vjp_tys,
        ),
    }
}

fn finalize_vjp_result(st: VjpState<'_>) -> Result<VjpResult, VjpError> {
    let out_module = st.builder.finish()?;
    validate_module(&out_module)?;
    let mut primal_math_catalog = JvpMathCatalog::new();
    for (&op, &fid) in &st.math_primal_clones {
        primal_math_catalog.register(op, fid);
    }
    let mut stats = st.stats;
    stats.nodes_emitted = out_module.nodes.len();
    Ok(VjpResult {
        module: out_module,
        func_map: st.func_map,
        primal_values: st.primal_values,
        cotangent_types: st.cotangent_types,
        primal_math_catalog,
        stats,
    })
}
