//! Strictly iterative `O(V + E)` control-flow driver, pre-declaration, and
//! worklist region translation for forward-mode JVP.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_hash::FastHashMap;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{EdgeFact, Purity, ZirType};
use crate::ir::{FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule};
use crate::validate::validate_module;

use super::analyze::{
    KinkAnalysis, analyze_kink_propagation, check_no_state_tokens, collect_target_funcs,
};
use super::carrier::{
    TangentVal, attach_not_diff_atom, dualize_primal_zir_type, is_differentiable_zir_type,
    tangent_zir_type,
};
use super::clone_math::clone_region_verbatim;
use super::ctrl_nodes::translate_node;
use super::ctrl_results::build_region_dual_results;
use super::emit::JvpBuilder;
use super::math::populate_math_wrapper_func;
use super::{JvpConfig, JvpError, JvpMathOp, JvpResult, JvpStats};

/// How parameters and results of a source region map onto its dual JVP region.
#[derive(Clone, Debug)]
pub(crate) enum RegionDualMode {
    /// Top-level `Function` body: params `[p.., t..]`, results packed as `Tuple(y, dy)` if `len == 1`.
    Function { may_kink: bool },
    /// `Lambda` body: params `[call_p.., call_t.., cap_p.., cap_t..]`, results packed if `len == 1`.
    Lambda {
        orig_param_count: usize,
        may_kink: bool,
    },
    /// `Gamma` branch or `ElseHandle` body: params `[p.., t..]`, results `[p_out.., t_out..]`.
    Forwarded { out_tan_tys: Vec<ZirType> },
    /// `ElseHandle` handler arm: params `[atom, p.., t..]`, results `[p_out.., t_out..]`.
    ElseHandler { out_tan_tys: Vec<ZirType> },
    /// `Theta` loop body: params `[p.., t..]`, results `[pred, p_next.., t_next..]`.
    ThetaBody { out_tan_tys: Vec<ZirType> },
}

/// One pending region job in the strictly iterative JVP translation worklist.
#[derive(Clone, Debug)]
pub(crate) enum RegionWorkItem {
    /// Translate `orig_rid` into dual-number `jvp_rid`.
    Dual {
        orig_rid: RegionId,
        jvp_rid: RegionId,
        mode: RegionDualMode,
    },
    /// Clone `orig_rid` verbatim into `dst_rid` (used for primal `JvpMathCatalog` helpers).
    Verbatim {
        orig_rid: RegionId,
        dst_rid: RegionId,
    },
}

/// Mutable state threaded through iterative forward-mode JVP translation.
pub(crate) struct JvpState<'a> {
    pub(crate) src: &'a ZirModule,
    pub(crate) config: &'a JvpConfig,
    pub(crate) builder: JvpBuilder,
    pub(crate) func_map: DenseMap<FuncId, FuncId>,
    pub(crate) math_primal_clones: FastHashMap<JvpMathOp, FuncId>,
    pub(crate) math_orig_to_clone: FastHashMap<FuncId, FuncId>,
    pub(crate) primal_values: DenseMap<ValueId, ValueId>,
    pub(crate) tangent_vals: DenseMap<ValueId, TangentVal>,
    pub(crate) tangent_types: DenseMap<ValueId, ZirType>,
    pub(crate) clone_values: DenseMap<ValueId, ValueId>,
    pub(crate) region_may_kink: Vec<bool>,
    pub(crate) func_may_kink: Vec<bool>,
    pub(crate) func_in_kink: Vec<bool>,
    pub(crate) slice_has_kinks: bool,
    pub(crate) worklist: Vec<RegionWorkItem>,
    pub(crate) stats: JvpStats,
}

impl<'a> JvpState<'a> {
    pub(crate) fn lookup_dual(
        &mut self,
        orig: ValueId,
        _site: NodeId,
    ) -> (ValueId, TangentVal, ZirType) {
        let p = self.primal_values.get(orig).copied().unwrap_or(ValueId(0));
        let t = self
            .tangent_vals
            .get(orig)
            .copied()
            .unwrap_or(TangentVal::Unit);
        let tty = self
            .tangent_types
            .get(orig)
            .cloned()
            .unwrap_or(ZirType::Unit);
        (p, t, tty)
    }

    pub(crate) fn record_dual(
        &mut self,
        orig: ValueId,
        primal: ValueId,
        tan: TangentVal,
        tan_ty: ZirType,
    ) {
        self.primal_values.insert(orig, primal);
        self.tangent_vals.insert(orig, tan);
        self.tangent_types.insert(orig, tan_ty);
    }

    pub(crate) fn lookup_primal_math_func(&self, op: JvpMathOp) -> Option<FuncId> {
        self.math_primal_clones.get(&op).copied()
    }

    pub(crate) fn is_region_kinky(&self, rid: RegionId) -> bool {
        self.region_may_kink
            .get(rid.index())
            .copied()
            .unwrap_or(false)
    }

    pub(crate) fn is_func_kinky(&self, fid: FuncId) -> bool {
        self.func_may_kink
            .get(fid.index())
            .copied()
            .unwrap_or(false)
    }

    pub(crate) fn is_func_in_kinky(&self, fid: FuncId) -> bool {
        self.func_in_kink.get(fid.index()).copied().unwrap_or(false)
    }
}

/// Entry point shared by [`super::jvp_module`] and [`super::jvp_function`].
pub(crate) fn run_jvp(
    src: &ZirModule,
    root: Option<FuncId>,
    config: &JvpConfig,
) -> Result<JvpResult, JvpError> {
    validate_module(src)?;
    let target_funcs = collect_target_funcs(src, root, config);
    check_no_state_tokens(src, root, &target_funcs, config)?;

    let kink_info = analyze_kink_propagation(src, &target_funcs, config);
    let mut st = init_state(src, config, kink_info);

    predeclare_math_clones(&mut st);
    predeclare_jvp_funcs(&mut st, &target_funcs)?;
    drain_worklist(&mut st)?;

    if let Some(entry_orig) = root.or(src.entry)
        && let Some(&jvp_entry) = st.func_map.get(entry_orig)
    {
        st.builder.set_entry(jvp_entry);
    }
    finalize_jvp_result(st)
}

fn init_state<'a>(src: &'a ZirModule, config: &'a JvpConfig, kinks: KinkAnalysis) -> JvpState<'a> {
    JvpState {
        src,
        config,
        builder: JvpBuilder::new(),
        func_map: DenseMap::with_capacity(src.funcs.len()),
        math_primal_clones: FastHashMap::default(),
        math_orig_to_clone: FastHashMap::default(),
        primal_values: DenseMap::with_capacity(src.values.len()),
        tangent_vals: DenseMap::with_capacity(src.values.len()),
        tangent_types: DenseMap::with_capacity(src.values.len()),
        clone_values: DenseMap::with_capacity(src.values.len()),
        region_may_kink: kinks.region_may_kink,
        func_may_kink: kinks.func_may_kink,
        func_in_kink: kinks.func_in_kink,
        slice_has_kinks: kinks.slice_has_kinks,
        worklist: Vec::new(),
        stats: JvpStats::default(),
    }
}

fn drain_worklist(st: &mut JvpState<'_>) -> Result<(), JvpError> {
    while let Some(item) = st.worklist.pop() {
        match item {
            RegionWorkItem::Verbatim { orig_rid, dst_rid } => {
                clone_region_verbatim(st, orig_rid, dst_rid)?;
            }
            RegionWorkItem::Dual {
                orig_rid,
                jvp_rid,
                mode,
            } => {
                translate_dual_region(st, orig_rid, jvp_rid, &mode)?;
                st.stats.regions_transformed += 1;
            }
        }
        if st.builder.has_err() {
            break;
        }
    }
    Ok(())
}

fn finalize_jvp_result(st: JvpState<'_>) -> Result<JvpResult, JvpError> {
    let out_module = st.builder.finish()?;
    validate_module(&out_module)?;

    let mut tangent_values: DenseMap<ValueId, Option<ValueId>> =
        DenseMap::with_capacity(st.src.values.len());
    for (vid, &tval) in st.tangent_vals.iter() {
        let mapped = match tval {
            TangentVal::Val(v) => Some(v),
            TangentVal::Zero | TangentVal::Unit => None,
        };
        tangent_values.insert(vid, mapped);
    }
    let mut stats = st.stats;
    stats.nodes_emitted = out_module.nodes.len();
    Ok(JvpResult {
        module: out_module,
        func_map: st.func_map,
        primal_values: st.primal_values,
        tangent_values,
        tangent_types: st.tangent_types,
        stats,
    })
}

fn predeclare_math_clones(st: &mut JvpState<'_>) {
    let mut entries: Vec<(FuncId, Option<JvpMathOp>)> = st
        .config
        .math
        .iter_funcs()
        .filter(|(_, op)| !matches!(op, JvpMathOp::Min | JvpMathOp::Max))
        .map(|(f, op)| (f, Some(op)))
        .collect();
    entries.sort_by_key(|(fid, _)| *fid);
    let mut seen: zed_hash::FastHashSet<FuncId> = entries.iter().map(|&(f, _)| f).collect();
    let mut queue: Vec<FuncId> = entries.iter().map(|&(f, _)| f).collect();
    let mut reg_stack: Vec<RegionId> = Vec::new();
    while let Some(fid) = queue.pop() {
        if let Some(fdef) = st.src.funcs.get(fid) {
            reg_stack.push(fdef.body);
        }
        while let Some(rid) = reg_stack.pop() {
            for &nid in st.src.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                let Some(kind) = st.src.nodes.get(nid).map(|n| n.kind) else {
                    continue;
                };
                if let NodeKind::Apply {
                    target: crate::ir::ApplyTarget::Direct(callee),
                } = kind
                {
                    if seen.insert(callee) {
                        entries.push((callee, None));
                        queue.push(callee);
                    }
                } else {
                    super::analyze::for_each_child_region(st.src, kind, |ch| reg_stack.push(ch));
                }
            }
        }
    }
    entries.sort_by_key(|(fid, _)| *fid);
    for (orig_fid, op_opt) in entries {
        let Some((fdef, body_reg)) = st
            .src
            .funcs
            .get(orig_fid)
            .copied()
            .and_then(|f| st.src.regions.get(f.body).map(|r| (f, r)))
        else {
            continue;
        };
        let specs: Vec<ParamSpec> = body_reg
            .params
            .iter()
            .map(|&pv| ParamSpec {
                name: st.src.values.get(pv).and_then(|d| d.name),
                fact: st
                    .src
                    .edge_fact(pv)
                    .cloned()
                    .unwrap_or_else(EdgeFact::unknown),
            })
            .collect();
        let (clone_fid, clone_body, clone_params) = st
            .builder
            .begin_function(fdef.name, &specs, false, fdef.span);
        for (&orig_p, &dst_p) in body_reg.params.iter().zip(clone_params.iter()) {
            st.clone_values.insert(orig_p, dst_p);
        }
        if let Some(op) = op_opt {
            st.math_primal_clones.insert(op, clone_fid);
        }
        st.math_orig_to_clone.insert(orig_fid, clone_fid);
        st.worklist.push(RegionWorkItem::Verbatim {
            orig_rid: fdef.body,
            dst_rid: clone_body,
        });
    }
}

fn predeclare_jvp_funcs(st: &mut JvpState<'_>, target_funcs: &[FuncId]) -> Result<(), JvpError> {
    for &orig_fid in target_funcs {
        let Some((fdef, orig_body)) = st
            .src
            .funcs
            .get(orig_fid)
            .copied()
            .and_then(|f| st.src.regions.get(f.body).map(|r| (f, r)))
        else {
            continue;
        };
        let in_kinky = st.is_func_in_kinky(orig_fid);
        let nd_opt = st.config.not_diff_atom();
        let mut specs = Vec::with_capacity(orig_body.params.len() * 2);
        for &pv in &orig_body.params {
            let mut fact = st
                .src
                .edge_fact(pv)
                .cloned()
                .unwrap_or_else(EdgeFact::unknown);
            fact.ty = dualize_primal_zir_type(&fact.ty, st.slice_has_kinks, nd_opt);
            specs.push(ParamSpec {
                name: st.src.values.get(pv).and_then(|d| d.name),
                fact,
            });
        }
        let mut param_tan_tys = Vec::with_capacity(orig_body.params.len());
        for &pv in &orig_body.params {
            let ty = st
                .src
                .edge_fact(pv)
                .map_or(ZirType::Unknown, |f| f.ty.clone());
            let mut tty = tangent_zir_type(&ty);
            if in_kinky {
                tty = attach_not_diff_atom(tty, nd_opt);
            }
            param_tan_tys.push(tty.clone());
            specs.push(ParamSpec::typed(None, tty));
        }
        let (jvp_fid, jvp_body, jvp_params) =
            st.builder
                .begin_function(fdef.name, &specs, fdef.exported, fdef.span);
        st.func_map.insert(orig_fid, jvp_fid);
        st.stats.funcs_transformed += 1;

        let m = orig_body.params.len();
        for (i, &orig_p) in orig_body.params.iter().enumerate() {
            let orig_ty = st
                .src
                .edge_fact(orig_p)
                .map_or(ZirType::Unknown, |f| f.ty.clone());
            let tan_ty = param_tan_tys.get(i).cloned().unwrap_or(ZirType::Unit);
            if let (Some(&p_vid), Some(&t_vid)) = (jvp_params.get(i), jvp_params.get(m + i)) {
                let tan = if is_differentiable_zir_type(&orig_ty) {
                    TangentVal::Val(t_vid)
                } else {
                    TangentVal::Unit
                };
                st.record_dual(orig_p, p_vid, tan, tan_ty);
            }
        }
        if let Some(math_op) = st.config.math.lookup_func(orig_fid) {
            populate_math_wrapper_func(st, orig_fid, math_op, jvp_body, &jvp_params, fdef.span)?;
        } else {
            let may_kink = st.is_func_kinky(orig_fid);
            st.worklist.push(RegionWorkItem::Dual {
                orig_rid: fdef.body,
                jvp_rid: jvp_body,
                mode: RegionDualMode::Function { may_kink },
            });
        }
    }
    Ok(())
}

fn translate_dual_region(
    st: &mut JvpState<'_>,
    orig_rid: RegionId,
    jvp_rid: RegionId,
    mode: &RegionDualMode,
) -> Result<(), JvpError> {
    let (node_ids, orig_results) = st
        .src
        .regions
        .get(orig_rid)
        .map_or((Vec::new(), Vec::new()), |r| {
            (r.nodes.clone(), r.results.clone())
        });
    let mut had_explicit_return = false;
    let mut return_span = Span::synthetic();
    for nid in node_ids {
        let kind = st.src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let span = st.src.node_span(nid).unwrap_or(Span::synthetic());
        if matches!(kind, NodeKind::Return) {
            had_explicit_return = true;
            return_span = span;
            continue;
        }
        check_node_purity(st.src, nid)?;
        translate_node(st, orig_rid, jvp_rid, nid, kind, mode, span)?;
    }
    let jvp_results = build_region_dual_results(st, jvp_rid, &orig_results, mode, return_span);
    st.builder.set_region_results(jvp_rid, &jvp_results);
    if had_explicit_return {
        st.builder.emit_return(jvp_rid, &jvp_results, return_span);
    }
    Ok(())
}

fn check_node_purity(src: &ZirModule, nid: NodeId) -> Result<(), JvpError> {
    for &ov in src.node_outputs(nid).unwrap_or(&[]) {
        if let Some(fact) = src.edge_fact(ov)
            && fact.purity != Purity::Pure
        {
            return Err(JvpError::ImpureNode {
                node: nid,
                purity: fact.purity,
            });
        }
    }
    Ok(())
}

pub(crate) fn region_kind_of(src: &ZirModule, rid: RegionId) -> RegionKind {
    src.regions
        .get(rid)
        .map_or(RegionKind::Function, |r| r.kind)
}
