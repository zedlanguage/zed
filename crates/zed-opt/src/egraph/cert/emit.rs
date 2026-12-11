//! Strictly iterative memoized union-explanation proof certificate emitter
//! (`R7-02a/egraph-cert`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_verify::egraph_verify::{
    CertJustification, CertLawFlags, CertNode, CertSort, CertStep, CertTermId, EGraphCert,
    TraceOrderPreservationWitness,
};

use super::super::core::EGraph;
use super::super::extract::ExtractedDag;
use super::super::node::{EClassId, ENode, ENodeId};
use super::super::proof::{ProofEdge, ProofEdgeId};
use super::super::rules::{EGraphRewriteRule, distributive_rule, standard_algebraic_rules};
use super::convert::{
    CertTermBuilder, build_trace_preservation_witness, extract_secret_annotations,
    materialize_raw_node, raw_enode_to_cert,
};
use super::emit_extracted::emit_extracted_proof;
use super::lca::ProofTreeIndex;
use super::witness::{EdgePlan, plan_edge_witness};
use super::{CertEmitConfig, CertEmitError, TraceOrderContext};

/// Emits a compact [`EGraphCert`] proving equivalence between e-nodes `src` and `dst`.
pub fn emit_egraph_cert_nodes(
    eg: &EGraph,
    src: ENodeId,
    dst: ENodeId,
    extra_rules: &[EGraphRewriteRule],
    cfg: &CertEmitConfig,
) -> Result<EGraphCert, CertEmitError> {
    validate_clean_egraph(eg)?;
    let _ = eg.raw_node(src)?;
    let _ = eg.raw_node(dst)?;
    let builtins = builtin_rule_catalog();
    let rule_map = build_rule_map(&builtins, extra_rules);
    let mut emitter = CertEmitter::new(eg, rule_map, cfg);
    if !emitter.lca.same_component(src, dst) {
        return Err(CertEmitError::NotEquivalent);
    }
    let init_tid = emitter.term_of(src)?;
    let fin_tid = emitter.term_of(dst)?;
    let root_step = emitter.emit_node_path_ensuring(src, dst)?;
    emitter.ensure_final_endpoint(init_tid, fin_tid, root_step)?;
    Ok(emitter.finish(init_tid, fin_tid, None))
}

/// Emits a compact [`EGraphCert`] proving equivalence between the creator
/// representative terms of `src_class` and `dst_class`.
pub fn emit_egraph_cert_classes(
    eg: &EGraph,
    src_class: EClassId,
    dst_class: EClassId,
    extra_rules: &[EGraphRewriteRule],
    cfg: &CertEmitConfig,
) -> Result<EGraphCert, CertEmitError> {
    validate_clean_egraph(eg)?;
    let rs = eg.find_immutable(src_class)?;
    let rd = eg.find_immutable(dst_class)?;
    if rs != rd {
        return Err(CertEmitError::NotEquivalent);
    }
    let src_node = eg.classes_ref()[src_class.0 as usize].rep_node;
    let dst_node = eg.classes_ref()[dst_class.0 as usize].rep_node;
    emit_egraph_cert_nodes(eg, src_node, dst_node, extra_rules, cfg)
}

/// Emits a compact [`EGraphCert`] proving end-to-end equivalence from
/// `initial_root_class`'s creator expression all the way to `extracted`.
pub fn emit_egraph_cert_for_extracted(
    eg: &EGraph,
    initial_root_class: EClassId,
    extracted: &ExtractedDag,
    extra_rules: &[EGraphRewriteRule],
    cfg: &CertEmitConfig,
) -> Result<EGraphCert, CertEmitError> {
    validate_clean_egraph(eg)?;
    let builtins = builtin_rule_catalog();
    let rule_map = build_rule_map(&builtins, extra_rules);
    let mut emitter = CertEmitter::new(eg, rule_map, cfg);
    let (init_tid, fin_tid) = emit_extracted_proof(&mut emitter, initial_root_class, extracted)?;
    Ok(emitter.finish(init_tid, fin_tid, None))
}

/// Emits an [`EGraphCert`] for `initial_root_class -> extracted` bound to a
/// verified `TraceOrderCert` exact-version & trace-acyclicity preservation witness.
pub fn emit_egraph_cert_with_trace_order(
    eg: &EGraph,
    initial_root_class: EClassId,
    extracted: &ExtractedDag,
    extra_rules: &[EGraphRewriteRule],
    cfg: &CertEmitConfig,
    trace_ctx: &TraceOrderContext<'_>,
) -> Result<EGraphCert, CertEmitError> {
    validate_clean_egraph(eg)?;
    let witness = build_trace_preservation_witness(
        trace_ctx.before_module,
        trace_ctx.before_trace,
        trace_ctx.after_module,
        trace_ctx.after_trace,
        trace_ctx.value_provenance,
        trace_ctx.interner,
    )?;
    let builtins = builtin_rule_catalog();
    let rule_map = build_rule_map(&builtins, extra_rules);
    let mut emitter = CertEmitter::new(eg, rule_map, cfg);
    let (init_tid, fin_tid) = emit_extracted_proof(&mut emitter, initial_root_class, extracted)?;
    Ok(emitter.finish(init_tid, fin_tid, Some(witness)))
}

fn validate_clean_egraph(eg: &EGraph) -> Result<(), CertEmitError> {
    if !eg.is_clean() {
        return Err(CertEmitError::DirtyEGraph);
    }
    Ok(())
}

fn builtin_rule_catalog() -> Vec<EGraphRewriteRule> {
    let mut rules = standard_algebraic_rules();
    rules.push(distributive_rule());
    rules
}

fn build_rule_map<'a>(
    builtins: &'a [EGraphRewriteRule],
    extra: &'a [EGraphRewriteRule],
) -> FastHashMap<u32, &'a EGraphRewriteRule> {
    let mut map = FastHashMap::default();
    for r in extra {
        map.insert(r.id, r);
    }
    for r in builtins {
        map.insert(r.id, r);
    }
    map
}

enum EmitWork {
    Start(ProofEdgeId),
    Finish(ProofEdgeId, EdgePlan),
}

pub(crate) struct CertEmitter<'a> {
    pub(crate) eg: &'a EGraph,
    pub(crate) lca: ProofTreeIndex,
    rule_map: FastHashMap<u32, &'a EGraphRewriteRule>,
    pub(crate) builder: CertTermBuilder,
    node_term_cache: Vec<Option<CertTermId>>,
    edge_cert_step: Vec<Option<u32>>,
    steps: Vec<CertStep>,
    max_steps: usize,
    max_chain_len: usize,
    active_flags: CertLawFlags,
    extra_secret_vars: Vec<u32>,
    var_sorts: Vec<(u32, CertSort)>,
}

impl<'a> CertEmitter<'a> {
    fn new(
        eg: &'a EGraph,
        rule_map: FastHashMap<u32, &'a EGraphRewriteRule>,
        cfg: &CertEmitConfig,
    ) -> Self {
        let mut var_sorts = cfg.var_sorts.clone();
        var_sorts.sort_by_key(|&(v, _)| v);
        var_sorts.dedup_by_key(|(v, _)| *v);
        Self {
            eg,
            lca: ProofTreeIndex::build(eg),
            rule_map,
            builder: CertTermBuilder::new(cfg.max_terms),
            node_term_cache: vec![None; eg.raw_nodes.len()],
            edge_cert_step: vec![None; eg.proof_edges().len()],
            steps: Vec::new(),
            max_steps: cfg.max_steps,
            max_chain_len: cfg
                .max_chain_len
                .clamp(2, zed_verify::egraph_verify::MAX_CERT_CHAIN_LEN),
            active_flags: cfg.active_flags,
            extra_secret_vars: cfg.extra_secret_vars.clone(),
            var_sorts,
        }
    }

    pub(crate) fn term_of(&mut self, nid: ENodeId) -> Result<CertTermId, CertEmitError> {
        materialize_raw_node(self.eg, &mut self.builder, &mut self.node_term_cache, nid)
    }

    pub(crate) fn cached_term(&self, nid: ENodeId) -> CertTermId {
        self.node_term_cache[nid.0 as usize].unwrap_or(CertTermId(0))
    }

    pub(crate) fn intern(&mut self, node: CertNode) -> Result<CertTermId, CertEmitError> {
        self.builder.intern(node)
    }

    pub(crate) fn push_step(
        &mut self,
        lhs: CertTermId,
        rhs: CertTermId,
        justification: CertJustification,
    ) -> Result<u32, CertEmitError> {
        if self.steps.len() >= self.max_steps {
            return Err(CertEmitError::LimitExceeded {
                field: "steps",
                count: self.steps.len().saturating_add(1),
                limit: self.max_steps,
            });
        }
        let id = u32::try_from(self.steps.len()).unwrap_or(u32::MAX);
        self.steps.push(CertStep {
            lhs,
            rhs,
            justification,
        });
        Ok(id)
    }

    pub(crate) fn chain_steps(
        &mut self,
        lhs: CertTermId,
        rhs: CertTermId,
        step_ids: &[u32],
    ) -> Result<Option<u32>, CertEmitError> {
        self.chain_steps_capped(lhs, rhs, step_ids, self.max_chain_len)
    }

    pub(crate) fn chain_steps_capped(
        &mut self,
        lhs: CertTermId,
        rhs: CertTermId,
        step_ids: &[u32],
        max_len: usize,
    ) -> Result<Option<u32>, CertEmitError> {
        let mut cur: Vec<u32> = step_ids
            .iter()
            .copied()
            .filter(|&sid| {
                let s = &self.steps[sid as usize];
                s.lhs != s.rhs
            })
            .collect();
        while cur.len() > max_len {
            let mut next = Vec::with_capacity(cur.len().div_ceil(max_len));
            for chunk in cur.chunks(max_len) {
                if chunk.len() == 1 {
                    next.push(chunk[0]);
                } else {
                    let c_lhs = self.steps[chunk[0] as usize].lhs;
                    let c_rhs = self.steps[chunk[chunk.len() - 1] as usize].rhs;
                    next.push(self.push_step(
                        c_lhs,
                        c_rhs,
                        CertJustification::Chain {
                            step_ids: chunk.to_vec(),
                        },
                    )?);
                }
            }
            cur = next;
        }
        match cur.as_slice() {
            [] => Ok(None),
            [only] => Ok(Some(*only)),
            _ => Ok(Some(self.push_step(
                lhs,
                rhs,
                CertJustification::Chain { step_ids: cur },
            )?)),
        }
    }

    /// Guarantees the final certificate obeys `verify_endpoints`: empty `steps`
    /// when `init_tid == fin_tid`, or `steps.last()` proving `(init_tid, fin_tid)`.
    pub(crate) fn ensure_final_endpoint(
        &mut self,
        init_tid: CertTermId,
        fin_tid: CertTermId,
        root_step: Option<u32>,
    ) -> Result<(), CertEmitError> {
        if init_tid == fin_tid {
            self.steps.clear();
            return Ok(());
        }
        let Some(sid) = root_step else {
            return Err(CertEmitError::NotEquivalent);
        };
        if (sid as usize) + 1 != self.steps.len() {
            let refl = self.push_step(fin_tid, fin_tid, CertJustification::Reflexivity)?;
            let _ = self.push_step(
                init_tid,
                fin_tid,
                CertJustification::Chain {
                    step_ids: vec![sid, refl],
                },
            )?;
        }
        Ok(())
    }

    /// Emits (and ensures) a proof connecting `term_of(src) == term_of(dst)`.
    pub(crate) fn emit_node_path_ensuring(
        &mut self,
        src: ENodeId,
        dst: ENodeId,
    ) -> Result<Option<u32>, CertEmitError> {
        self.emit_node_path(src, dst, true)
    }

    pub(crate) fn emit_node_path_memo(
        &mut self,
        src: ENodeId,
        dst: ENodeId,
    ) -> Result<Option<u32>, CertEmitError> {
        self.emit_node_path(src, dst, false)
    }

    fn emit_node_path(
        &mut self,
        src: ENodeId,
        dst: ENodeId,
        ensure: bool,
    ) -> Result<Option<u32>, CertEmitError> {
        let s_tid = self.term_of(src)?;
        let d_tid = self.term_of(dst)?;
        if s_tid == d_tid {
            return Ok(None);
        }
        let path = self
            .lca
            .explain_lca(src, dst)
            .ok_or(CertEmitError::NotEquivalent)?;
        let mut sids = Vec::with_capacity(path.len());
        for ps in path {
            let sid = if ensure {
                self.ensure_edge_proved(ps.edge_id)?
            } else {
                self.edge_cert_step[ps.edge_id.0 as usize].ok_or(
                    CertEmitError::WitnessNotFound {
                        edge_id: ps.edge_id.0,
                    },
                )?
            };
            sids.push(sid);
        }
        self.chain_steps(s_tid, d_tid, &sids)
    }

    fn ensure_edge_proved(&mut self, root_edge: ProofEdgeId) -> Result<u32, CertEmitError> {
        if let Some(sid) = self.edge_cert_step[root_edge.0 as usize] {
            return Ok(sid);
        }
        let mut stack = vec![EmitWork::Start(root_edge)];
        while let Some(task) = stack.pop() {
            match task {
                EmitWork::Start(eid) => self.expand_edge_deps(eid, &mut stack)?,
                EmitWork::Finish(eid, plan) => {
                    let edge = self.eg.proof_edges()[eid.0 as usize];
                    let sid = self.finish_edge_plan(&edge, plan)?;
                    self.edge_cert_step[eid.0 as usize] = Some(sid);
                }
            }
        }
        self.edge_cert_step[root_edge.0 as usize].ok_or(CertEmitError::WitnessNotFound {
            edge_id: root_edge.0,
        })
    }

    fn expand_edge_deps(
        &self,
        eid: ProofEdgeId,
        stack: &mut Vec<EmitWork>,
    ) -> Result<(), CertEmitError> {
        if self.edge_cert_step[eid.0 as usize].is_some() {
            return Ok(());
        }
        let edge = self.eg.proof_edges()[eid.0 as usize];
        let plan = plan_edge_witness(self.eg, &self.lca, &edge, &self.rule_map)?;
        let mut subpaths = Vec::new();
        plan.collect_subpaths(self.eg, &edge, &mut subpaths);
        let mut deps = Vec::new();
        for (u, v) in subpaths {
            if let Some(p) = self.lca.explain_lca(u, v) {
                for ps in p {
                    if ps.edge_id.0 >= eid.0 {
                        return Err(CertEmitError::WitnessNotFound { edge_id: eid.0 });
                    }
                    if self.edge_cert_step[ps.edge_id.0 as usize].is_none() {
                        deps.push(ps.edge_id);
                    }
                }
            }
        }
        stack.push(EmitWork::Finish(eid, plan));
        for dep in deps.into_iter().rev() {
            stack.push(EmitWork::Start(dep));
        }
        Ok(())
    }

    fn finish_edge_plan(&mut self, edge: &ProofEdge, plan: EdgePlan) -> Result<u32, CertEmitError> {
        let l_tid = self.term_of(edge.lhs)?;
        let r_tid = self.term_of(edge.rhs)?;
        if l_tid == r_tid {
            return self.push_step(l_tid, r_tid, CertJustification::Reflexivity);
        }
        let maybe_sid = match plan {
            EdgePlan::Congruence(p) => self.finish_congruence(l_tid, r_tid, p)?,
            EdgePlan::Rule(p) => self.finish_rule(edge, l_tid, r_tid, p)?,
            EdgePlan::Fold(p) => self.finish_fold(edge, l_tid, r_tid, p)?,
            EdgePlan::AcCanon(p) => self.finish_ac_canon(edge, l_tid, r_tid, p)?,
        };
        match maybe_sid {
            Some(sid) => Ok(sid),
            None => self.push_step(l_tid, r_tid, CertJustification::Reflexivity),
        }
    }

    fn finish(
        self,
        initial_root: CertTermId,
        final_root: CertTermId,
        trace_preservation: Option<TraceOrderPreservationWitness>,
    ) -> EGraphCert {
        let (secret_vars, secret_roots) = extract_secret_annotations(
            self.eg,
            &self.node_term_cache,
            self.builder.terms(),
            &self.extra_secret_vars,
        );
        let terms = self.builder.into_terms();
        EGraphCert::new(terms, initial_root, final_root, self.steps)
            .with_secrets(secret_vars, secret_roots)
            .with_active_flags(self.active_flags)
            .with_trace_preservation(trace_preservation)
            .with_var_sorts(self.var_sorts)
    }
}

pub(crate) fn rebuild_cert_node_with_children(raw: &ENode, child_tids: &[CertTermId]) -> CertNode {
    let mut idx = 0usize;
    raw_enode_to_cert(raw, |_| {
        let tid = child_tids[idx];
        idx += 1;
        tid
    })
}
