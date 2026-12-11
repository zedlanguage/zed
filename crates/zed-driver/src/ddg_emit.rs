#![forbid(unsafe_code)]

//! Production `O(V + E)` compiler emitter populating canonical α-invariant
//! [`ValueDdgRank`] tables (`ZirModule::ddg_ranks`) and assembling module-bound
//! [`TraceOrderCert`] certificates across DDG Tiers 1–3 (`R5-U2` / `F3`).

use zed_diag::DiagBag;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_stage::{RecEffectsTable, StagedUnit};
use zed_verify::{TraceOrderCert, TraceOrderReport, verify_trace_order_cert};
use zed_zir::{
    ApplyTarget, DdgEdgeRank, FuncId, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueDdgRank,
    ValueId, VersionRank, ZirModule, alpha_hash_module,
};

use crate::ddg_emit_rec::collect_verified_rec_certs;
use crate::diag_bridge::DiagFormat;
use crate::pipeline::CompiledUnit;
use crate::{DriverError, rt_err};

enum EmitWork {
    EnterRegion {
        rid: RegionId,
        param_sources: Option<(NodeId, usize, usize)>,
    },
    VisitNode {
        nid: NodeId,
        reg_kind: RegionKind,
    },
    FinishNode {
        nid: NodeId,
        reg_kind: RegionKind,
    },
}

/// Populates `module.ddg_ranks` in a single `O(V + E)` iterative topological sweep
/// and builds a module-bound [`TraceOrderCert`] without attached recursion effects.
pub fn emit_module_ddg_ranks(
    module: &mut ZirModule,
    interner: &Interner,
) -> Result<TraceOrderCert, DriverError> {
    emit_module_ddg_ranks_with_effects(module, None, interner)
}

/// Populates `module.ddg_ranks` in `O(V + E)` and builds a module-bound
/// [`TraceOrderCert`], attaching verified callee-first [`zed_verify::TerminationCert`]s
/// from `rec_effects` for every recursive call-graph SCC present in `module`.
pub fn emit_module_ddg_ranks_with_effects(
    module: &mut ZirModule,
    rec_effects: Option<&RecEffectsTable>,
    interner: &Interner,
) -> Result<TraceOrderCert, DriverError> {
    let (term_certs, rec_func_scc) = match rec_effects {
        Some(fx) => collect_verified_rec_certs(module, fx, interner),
        None => (Vec::new(), FastHashMap::default()),
    };
    populate_topological_ddg_ranks(module, &rec_func_scc);
    let witnesses = crate::ddg_emit_tier3::apply_tier2_and_tier3_witnesses(module);
    let alpha = alpha_hash_module(module, interner).map_err(rt_err)?;
    Ok(TraceOrderCert::new_with_bindings(
        alpha,
        witnesses.disjoint,
        witnesses.hyperplanes,
        witnesses.gen_lags,
        witnesses.wave_delays,
        term_certs,
    ))
}

/// Independently verifies the compiler-emitted [`TraceOrderCert`] of `unit`
/// against either its `ResidualZir` (`use_residual = true`) or `PreSpecZir`.
pub fn verify_compiled_trace_order(
    unit: &CompiledUnit,
    use_residual: bool,
) -> Result<TraceOrderReport, DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    let (module, cert) = if use_residual {
        let res = unit.residual().ok_or(DriverError::MissingEntry)?;
        let cert = unit
            .trace_order_cert
            .as_ref()
            .ok_or(DriverError::MissingEntry)?;
        (&res.residual_module, cert)
    } else {
        let elab = unit.elaborated().ok_or(DriverError::MissingEntry)?;
        let cert = unit
            .pre_spec_trace_order_cert
            .as_ref()
            .ok_or(DriverError::MissingEntry)?;
        (&elab.module, cert)
    };
    verify_trace_order_cert(module, cert, &unit.interner).map_err(rt_err)
}

pub(crate) fn attach_compiled_ddg_certs(
    staged: &mut StagedUnit,
    diagnostics: &DiagBag,
    interner: &Interner,
) -> Result<(Option<TraceOrderCert>, Option<TraceOrderCert>), DriverError> {
    if diagnostics.has_errors() {
        return Ok((None, None));
    }
    let pre_cert = if let Some(elab) = staged.elaborated.as_mut() {
        elab.kernel.arena.codec_eval = Some(crate::codec_eval::apply);
        elab.kernel.arena.dbsp_eval = Some(crate::dbsp_eval::apply);
        elab.kernel.arena.grammar_eval = Some(zed_kernel::GrammarEvaluator(
            crate::r7_wire_eval::eval_grammar,
        ));
        elab.kernel.arena.store_eval =
            Some(zed_kernel::StoreEvaluator(crate::r7_wire_eval::eval_store));
        let cert = emit_module_ddg_ranks_with_effects(
            &mut elab.module,
            Some(&staged.rec_effects),
            interner,
        )?;
        staged.pre_spec_hash = Some(cert.module_alpha_hash);
        if let Some(res) = staged.residual.as_mut() {
            res.pre_spec_hash = cert.module_alpha_hash;
        }
        Some(cert)
    } else {
        None
    };
    let res_cert = if let Some(res) = staged.residual.as_mut() {
        Some(emit_module_ddg_ranks_with_effects(
            &mut res.residual_module,
            Some(&staged.rec_effects),
            interner,
        )?)
    } else {
        None
    };
    Ok((pre_cert, res_cert))
}

struct EmitState {
    next_step: u64,
    rank_by_val: Vec<Option<VersionRank>>,
    seen: Vec<bool>,
    ranks: Vec<ValueDdgRank>,
}

fn populate_topological_ddg_ranks(module: &mut ZirModule, rec_func_scc: &FastHashMap<FuncId, u32>) {
    let val_count = module.values.len();
    let mut state = EmitState {
        next_step: 0,
        rank_by_val: vec![None; val_count],
        seen: vec![false; val_count],
        ranks: Vec::with_capacity(val_count),
    };
    let mut stack: Vec<EmitWork> = Vec::new();

    for (_, func) in module.funcs.iter_enumerated() {
        state.next_step = 0;
        stack.clear();
        stack.push(EmitWork::EnterRegion {
            rid: func.body,
            param_sources: None,
        });
        while let Some(item) = stack.pop() {
            match item {
                EmitWork::EnterRegion { rid, param_sources } => {
                    emit_region_entry(module, rid, param_sources, &mut state, &mut stack);
                }
                EmitWork::VisitNode { nid, reg_kind } => {
                    push_node_children(module, nid, reg_kind, &mut stack);
                }
                EmitWork::FinishNode { nid, reg_kind } => {
                    emit_node_outputs(module, nid, reg_kind, rec_func_scc, &mut state);
                }
            }
        }
    }
    module.ddg_ranks = state.ranks;
}

fn emit_region_entry(
    module: &ZirModule,
    rid: RegionId,
    param_sources: Option<(NodeId, usize, usize)>,
    state: &mut EmitState,
    stack: &mut Vec<EmitWork>,
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    let reg_kind = reg.kind;
    let param_edge = if is_branch_region(reg_kind) {
        DdgEdgeRank::Tier2BranchInduced
    } else {
        DdgEdgeRank::Tier1Static
    };
    for (p_idx, &vid) in reg.params.iter().enumerate() {
        let idx = vid.0 as usize;
        if state.seen.get(idx).copied().unwrap_or(true) {
            continue;
        }
        state.seen[idx] = true;
        let source = param_sources.and_then(|(pnid, in_off, p_off)| {
            let slot = p_idx.checked_sub(p_off)?;
            let inp = *module.node_inputs(pnid)?.get(in_off + slot)?;
            state
                .rank_by_val
                .get(inp.0 as usize)
                .copied()
                .flatten()
                .map(|_| inp)
        });
        let vr = VersionRank::new(0, state.next_step);
        state.next_step += 1;
        state.rank_by_val[idx] = Some(vr);
        state
            .ranks
            .push(ValueDdgRank::new(vid, source, param_edge, vr));
    }
    for &nid in reg.nodes.iter().rev() {
        stack.push(EmitWork::VisitNode { nid, reg_kind });
    }
}

fn push_node_children(
    module: &ZirModule,
    nid: NodeId,
    reg_kind: RegionKind,
    stack: &mut Vec<EmitWork>,
) {
    stack.push(EmitWork::FinishNode { nid, reg_kind });
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    match node.kind {
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]).iter().rev() {
                stack.push(EmitWork::EnterRegion {
                    rid: br,
                    param_sources: Some((nid, 1, 0)),
                });
            }
        }
        NodeKind::ParBool { branches, .. } => {
            for &br in module
                .par_bool_branches(branches)
                .unwrap_or(&[])
                .iter()
                .rev()
            {
                stack.push(EmitWork::EnterRegion {
                    rid: br,
                    param_sources: Some((nid, 0, 0)),
                });
            }
        }
        NodeKind::Theta { body } => {
            stack.push(EmitWork::EnterRegion {
                rid: body,
                param_sources: Some((nid, 0, 0)),
            });
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            stack.push(EmitWork::EnterRegion {
                rid: body,
                param_sources: Some((nid, 0, param_count as usize)),
            });
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if let Some(def_r) = default_arm {
                stack.push(EmitWork::EnterRegion {
                    rid: def_r,
                    param_sources: Some((nid, 0, 1)),
                });
            }
            for arm in module.else_arms(arms).unwrap_or(&[]).iter().rev() {
                stack.push(EmitWork::EnterRegion {
                    rid: arm.handler,
                    param_sources: Some((nid, 0, 1)),
                });
            }
            stack.push(EmitWork::EnterRegion {
                rid: body,
                param_sources: Some((nid, 0, 0)),
            });
        }
        _ => {}
    }
}

fn emit_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    reg_kind: RegionKind,
    rec_func_scc: &FastHashMap<FuncId, u32>,
    state: &mut EmitState,
) {
    let Some(node) = module.nodes.get(nid).copied() else {
        return;
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    if outputs.is_empty() {
        return;
    }
    let max_dep = latest_dependency(module, node.kind, inputs, &state.rank_by_val);
    let (edge_rank, source) = classify_node_edge(
        node.kind,
        reg_kind,
        inputs,
        max_dep,
        rec_func_scc,
        &state.rank_by_val,
    );
    for &out in outputs {
        let idx = out.0 as usize;
        if state.seen.get(idx).copied().unwrap_or(true) {
            continue;
        }
        state.seen[idx] = true;
        let vr = VersionRank::new(0, state.next_step);
        state.next_step += 1;
        state.rank_by_val[idx] = Some(vr);
        state
            .ranks
            .push(ValueDdgRank::new(out, source, edge_rank, vr));
    }
}

fn latest_dependency(
    module: &ZirModule,
    kind: NodeKind,
    inputs: &[ValueId],
    rank_by_val: &[Option<VersionRank>],
) -> Option<(VersionRank, ValueId)> {
    let mut best = inputs
        .iter()
        .filter_map(|&v| {
            rank_by_val
                .get(v.0 as usize)
                .copied()
                .flatten()
                .map(|r| (r, v))
        })
        .max();
    let mut absorb = |rid: RegionId| {
        let res_slice = module.regions.get(rid).map_or(&[][..], |r| &r.results);
        for &rv in res_slice {
            if let Some(r) = rank_by_val.get(rv.0 as usize).copied().flatten() {
                let cand = (r, rv);
                best = Some(best.map_or(cand, |cur| if cand > cur { cand } else { cur }));
            }
        }
    };
    match kind {
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                absorb(br);
            }
        }
        NodeKind::ParBool { branches, .. } => {
            for &br in module.par_bool_branches(branches).unwrap_or(&[]) {
                absorb(br);
            }
        }
        NodeKind::Theta { body } => absorb(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            absorb(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                absorb(arm.handler);
            }
            if let Some(def_r) = default_arm {
                absorb(def_r);
            }
        }
        _ => {}
    }
    best
}

fn classify_node_edge(
    kind: NodeKind,
    reg_kind: RegionKind,
    inputs: &[ValueId],
    max_dep: Option<(VersionRank, ValueId)>,
    rec_func_scc: &FastHashMap<FuncId, u32>,
    rank_by_val: &[Option<VersionRank>],
) -> (DdgEdgeRank, Option<ValueId>) {
    if let NodeKind::Apply {
        target: ApplyTarget::Direct(callee),
    } = kind
        && let Some(&scc_id) = rec_func_scc.get(&callee)
    {
        return (
            DdgEdgeRank::Tier3RecCall { scc_id },
            max_dep.map(|(_, v)| v),
        );
    }
    if let NodeKind::Prim(
        PrimOp::ArrayGet
        | PrimOp::MapGet
        | PrimOp::BytesGet
        | PrimOp::RangeGet
        | PrimOp::StrCharAt
        | PrimOp::StrByteAt
        | PrimOp::CollPatch,
    ) = kind
        && let Some(&coll_v) = inputs.first()
        && let Some(coll_rank) = rank_by_val.get(coll_v.0 as usize).copied().flatten()
    {
        return (
            DdgEdgeRank::Tier2VersionedRead {
                ver_epoch: coll_rank.epoch,
            },
            Some(coll_v),
        );
    }
    if matches!(
        kind,
        NodeKind::Gamma { .. } | NodeKind::ElseHandle { .. } | NodeKind::ParBool { .. }
    ) || is_branch_region(reg_kind)
    {
        return (DdgEdgeRank::Tier2BranchInduced, max_dep.map(|(_, v)| v));
    }
    (DdgEdgeRank::Tier1Static, max_dep.map(|(_, v)| v))
}

const fn is_branch_region(kind: RegionKind) -> bool {
    matches!(
        kind,
        RegionKind::GammaBranch
            | RegionKind::ElseBody
            | RegionKind::ElseHandler
            | RegionKind::ParBoolBranch
    )
}

#[cfg(test)]
mod tests {
    use zed_diag::DiagBag;
    use zed_intern::Interner;
    use zed_span::FileId;
    use zed_stage::{StageLimits, compile_unit_interleaved};
    use zed_zir::{FuncId, RegionId};

    use super::attach_compiled_ddg_certs;
    use crate::DriverError;

    #[test]
    fn attach_compiled_ddg_certs_propagates_pre_and_residual_errors() -> Result<(), DriverError> {
        let src = "main() -> int = 1 + 2;\n";
        let empty = DiagBag::default();

        // 1. Corrupting `elaborated` module MUST propagate `Err(DriverError::Runtime(_))`.
        let mut i1 = Interner::new();
        let mut bad_pre =
            compile_unit_interleaved(FileId(0), src, &mut i1, StageLimits::default())?;
        if let Some(elab) = bad_pre.elaborated.as_mut()
            && let Some(f) = elab.module.funcs.get_mut(FuncId(0))
        {
            f.body = RegionId(999);
        }
        assert!(matches!(
            attach_compiled_ddg_certs(&mut bad_pre, &empty, &i1),
            Err(DriverError::Runtime(_))
        ));

        // 2. Corrupting `residual` module MUST propagate `Err(DriverError::Runtime(_))`.
        let mut i2 = Interner::new();
        let mut bad_res =
            compile_unit_interleaved(FileId(0), src, &mut i2, StageLimits::default())?;
        if let Some(res) = bad_res.residual.as_mut()
            && let Some(f) = res.residual_module.funcs.get_mut(FuncId(0))
        {
            f.body = RegionId(999);
        }
        assert!(matches!(
            attach_compiled_ddg_certs(&mut bad_res, &empty, &i2),
            Err(DriverError::Runtime(_))
        ));
        Ok(())
    }
}
