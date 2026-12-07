//! Strictly `O(|AST| + V + E)` Tarjan-SCC callable taint summary solver,
//! top-level driver, and dense [`TaintTable`] finalization (`design/04-04 §6.1`,
//! `design/05-02 §2.5`).

#![forbid(unsafe_code)]

use zed_diag::DiagBag;
use zed_ds::{DenseMap, DiGraph, DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, DefKind, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, ExprId};

use crate::effects::EffectTable;

use super::hof_carry::{OuterCaptures, make_invalid_facet_violation, param_bit};
use super::lattice::{TaintLattice, TaintSet};
use super::sink_flow::SinkFlowState;
use super::sink_val::ParamFnCall;
use super::sinks::{SanitizerAuditEntry, TaintConfig, TaintViolation, make_return_violation};
use super::transfer::{TaintVal, extract_secret_subset, untrusted_id};
use super::{TaintSummary, TaintTable, compute_taint_summary_digest, tv_to_summary};

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(super) enum TaintNodeKey {
    Def(DefId),
    Lambda(ExprId),
    TopDecl(DeclId),
    ParamDefault(ExprId),
    StructFieldDefault(SymId, SymId),
}

pub(super) struct CallableMeta {
    pub(super) key: TaintNodeKey,
    pub(super) name: String,
    pub(super) span: Span,
    pub(super) body: Option<ExprId>,
    pub(super) extra_exprs: Vec<ExprId>,
    pub(super) params: Vec<ParamTaintInfo>,
    pub(super) is_value_bind: bool,
    pub(super) is_sanitizer: bool,
    pub(super) in_cryptosafe: bool,
    pub(super) is_foreign_source: bool,
    pub(super) declared_annot_taint: Option<TaintSet>,
    pub(super) declared_ret_taint: Option<TaintSet>,
    pub(super) ret_span: Span,
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ParamTaintInfo {
    pub(super) name: SymId,
    pub(super) def_id: Option<DefId>,
    pub(super) declared_taint: Option<TaintSet>,
    pub(super) default_expr: Option<ExprId>,
    pub(super) default_nid: Option<u32>,
    pub(super) span: Span,
}

pub(super) struct TaintBuilder<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) selected_calls: Option<&'a DenseMap<u32, DefId>>,
    pub(super) effects: &'a EffectTable,
    pub(super) interner: &'a Interner,
    pub(super) config: &'a TaintConfig,
    pub(super) lattice: TaintLattice,
    pub(super) nodes: Vec<CallableMeta>,
    pub(super) node_parent: Vec<Option<u32>>,
    pub(super) node_idx: FastHashMap<TaintNodeKey, u32>,
    pub(super) binder_defs: FastHashMap<(SymId, Span), DefId>,
    pub(super) port_defs: FastHashSet<DefId>,
    pub(super) def_var_taint: FastHashMap<DefId, TaintVal>,
    pub(super) def_outer_pmask: FastHashMap<DefId, OuterCaptures>,
    pub(super) def_readers: FastHashMap<DefId, Vec<usize>>,
    pub(super) def_reader_seen: FastHashSet<(DefId, usize)>,
    pub(super) node_captured_pmask: Vec<OuterCaptures>,
    pub(super) lambda_param_taint: FastHashMap<(ExprId, usize), TaintSet>,
    pub(super) raw_alias_binds: Vec<(DefId, ExprId, Option<u32>)>,
    pub(super) local_fn_aliases: FastHashMap<DefId, Vec<u32>>,
    pub(super) flows: SinkFlowState,
    pub(super) value_bind_nodes: FastHashMap<DefId, u32>,
    pub(super) bind_alias_defs: FastHashMap<DefId, Vec<DefId>>,
    pub(super) method_defs: FastHashMap<SymId, Vec<u32>>,
    pub(super) fn_defs: FastHashMap<SymId, Vec<u32>>,
    pub(super) sanitizer_by_def: FastHashMap<DefId, usize>,
    pub(super) sanitizer_by_prelude: FastHashMap<String, usize>,
    pub(super) sanitizers: Vec<SanitizerAuditEntry>,
    pub(super) cur_eval_nid: Option<u32>,
    pub(super) record_flows: bool,
    pub(super) dirty_nodes: Vec<usize>,
    pub(super) cur_sink_pmask: u64,
    pub(super) node_sink_pmask: Vec<u64>,
    pub(super) node_param_fn_calls: Vec<Vec<ParamFnCall>>,
    pub(super) node_param_fn_seen: Vec<FastHashSet<ParamFnCall>>,
}

/// Runs dead-branch-excluded `O(|AST| + V + E)` taint analysis over a unit using
/// [`TaintConfig::standard`].
#[must_use]
pub fn analyze_unit_taint(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    selected_calls: Option<&DenseMap<u32, DefId>>,
    effects: &EffectTable,
    interner: &Interner,
) -> TaintTable {
    analyze_unit_taint_with_config(
        ast,
        top_decls,
        resolved,
        selected_calls,
        effects,
        interner,
        &TaintConfig::standard(),
    )
}

/// Runs dead-branch-excluded `O(|AST| + V + E)` taint analysis over a unit with
/// explicit [`TaintConfig`].
#[must_use]
pub fn analyze_unit_taint_with_config(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    selected_calls: Option<&DenseMap<u32, DefId>>,
    effects: &EffectTable,
    interner: &Interner,
    config: &TaintConfig,
) -> TaintTable {
    let mut b = TaintBuilder::new(ast, resolved, selected_calls, effects, interner, config);
    b.collect_unit(top_decls);
    b.resolve_collected_aliases();
    let (graph, summaries) = b.solve_callable_sccs();
    let mut summaries = b.converge_closure_and_var_flows(&graph, summaries);
    for s in &mut summaries {
        s.digest = compute_taint_summary_digest(s, &b.lattice);
    }
    let mut expr_vals: DenseMap<u32, TaintVal> = DenseMap::new();
    let mut violations = Vec::new();
    let mut diags = DiagBag::new();

    b.record_flows = false;
    b.check_all_callables(&summaries, &mut expr_vals, &mut violations);
    if b.lattice.overflowed() {
        let span = b.nodes.first().map_or_else(Span::synthetic, |n| n.span);
        violations.push(make_invalid_facet_violation(span));
    }

    violations.sort_by_key(|v| (v.span.file.0, v.span.start, v.span.end));
    for v in &violations {
        diags.push(v.diag.clone());
    }
    b.finish_table(summaries, expr_vals, violations, diags)
}

impl<'a> TaintBuilder<'a> {
    fn new(
        ast: &'a AstArena,
        resolved: &'a ResolvedUnit,
        selected_calls: Option<&'a DenseMap<u32, DefId>>,
        effects: &'a EffectTable,
        interner: &'a Interner,
        config: &'a TaintConfig,
    ) -> Self {
        let mut binder_defs = FastHashMap::default();
        for (id, info) in resolved.defs.iter_enumerated() {
            if matches!(info.kind, DefKind::Param | DefKind::Local | DefKind::Value) {
                binder_defs.insert((info.name, info.span), id);
            }
        }
        Self {
            ast,
            resolved,
            selected_calls,
            effects,
            interner,
            config,
            lattice: config.base_lattice.clone(),
            nodes: Vec::new(),
            node_parent: Vec::new(),
            node_idx: FastHashMap::default(),
            binder_defs,
            port_defs: FastHashSet::default(),
            def_var_taint: FastHashMap::default(),
            def_outer_pmask: FastHashMap::default(),
            def_readers: FastHashMap::default(),
            def_reader_seen: FastHashSet::default(),
            node_captured_pmask: Vec::new(),
            lambda_param_taint: FastHashMap::default(),
            raw_alias_binds: Vec::new(),
            local_fn_aliases: FastHashMap::default(),
            flows: SinkFlowState::default(),
            value_bind_nodes: FastHashMap::default(),
            bind_alias_defs: FastHashMap::default(),
            method_defs: FastHashMap::default(),
            fn_defs: FastHashMap::default(),
            sanitizer_by_def: FastHashMap::default(),
            sanitizer_by_prelude: FastHashMap::default(),
            sanitizers: Vec::new(),
            cur_eval_nid: None,
            record_flows: true,
            dirty_nodes: Vec::new(),
            cur_sink_pmask: 0,
            node_sink_pmask: Vec::new(),
            node_param_fn_calls: Vec::new(),
            node_param_fn_seen: Vec::new(),
        }
    }

    fn solve_callable_sccs(&mut self) -> (DiGraph, Vec<TaintSummary>) {
        self.node_captured_pmask = vec![OuterCaptures::EMPTY; self.nodes.len()];
        self.node_sink_pmask = vec![0; self.nodes.len()];
        self.node_param_fn_calls = vec![Vec::new(); self.nodes.len()];
        self.node_param_fn_seen = vec![FastHashSet::default(); self.nodes.len()];
        let mut gb = DiGraphBuilder::with_nodes(self.nodes.len());
        let mut callees = Vec::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            let caller = DsNodeId(nid as u32);
            if let Some(body) = meta.body {
                self.add_live_call_edges(body, caller, &mut gb, &mut callees);
            }
            for &extra in &meta.extra_exprs {
                self.add_live_call_edges(extra, caller, &mut gb, &mut callees);
            }
        }
        let graph = gb.build();
        let sccs = tarjan_scc(&graph);
        let mut summaries: Vec<TaintSummary> =
            self.nodes.iter().map(|m| self.seed_summary(m)).collect();
        let mut scratch_exprs = DenseMap::new();
        self.record_flows = true;
        for comp in &sccs.components {
            let cyclic =
                comp.len() > 1 || (comp.len() == 1 && graph.successors(comp[0]).contains(&comp[0]));
            if !cyclic {
                let nid = comp[0].index();
                summaries[nid] = self.compute_node_summary(nid, &summaries, &mut scratch_exprs);
                continue;
            }
            self.solve_cyclic_scc(comp, &graph, &mut summaries, &mut scratch_exprs);
        }
        (graph, summaries)
    }

    fn seed_summary(&self, meta: &CallableMeta) -> TaintSummary {
        let mut val = meta.declared_annot_taint.unwrap_or(TaintSet::CLEAN);
        if meta.is_foreign_source && meta.body.is_none() {
            val = val.join(self.lattice.singleton(untrusted_id()));
        }
        if meta.body.is_none()
            && let Some(rt) = meta.declared_ret_taint
        {
            val = val.join(rt);
        }
        let secret = extract_secret_subset(val, &self.lattice);
        TaintSummary {
            value_taint: if meta.is_sanitizer {
                meta.declared_ret_taint.unwrap_or(TaintSet::CLEAN)
            } else {
                val
            },
            domain_taint: TaintSet::CLEAN,
            secret_taint: secret,
            param_to_return_mask: 0,
            param_sink_mask: 0,
            is_sanitizer: meta.is_sanitizer,
            in_cryptosafe: meta.in_cryptosafe,
            declared_return_taint: meta.declared_ret_taint,
            digest: zed_hash::Digest::ZERO,
        }
    }

    pub(super) fn compute_node_summary(
        &mut self,
        nid: usize,
        summaries: &[TaintSummary],
        expr_vals: &mut DenseMap<u32, TaintVal>,
    ) -> TaintSummary {
        let Some(body) = self.nodes[nid].body else {
            return summaries[nid];
        };
        let is_san = self.nodes[nid].is_sanitizer;
        let is_val_bind = self.nodes[nid].is_value_bind;
        let in_cs = self.nodes[nid].in_cryptosafe;
        let declared_ret = self.nodes[nid].declared_ret_taint;
        let declared_annot = self.nodes[nid]
            .declared_annot_taint
            .unwrap_or(TaintSet::CLEAN);
        let prev_nid = self.cur_eval_nid;
        self.cur_eval_nid = Some(nid as u32);
        let prev_sink = std::mem::replace(&mut self.cur_sink_pmask, 0);
        let mut locals = self.seed_param_locals(nid);
        let mut body_val =
            self.eval_expr_tree(body, in_cs, summaries, &mut locals, expr_vals, None);
        if is_val_bind && !self.nodes[nid].extra_exprs.is_empty() {
            let extras = self.nodes[nid].extra_exprs.clone();
            for ex in extras {
                let ev = self.eval_expr_tree(ex, in_cs, summaries, &mut locals, expr_vals, None);
                body_val = body_val.join(ev);
            }
        }
        self.cur_eval_nid = prev_nid;
        let sink_mask = std::mem::replace(&mut self.cur_sink_pmask, prev_sink)
            | self.node_sink_pmask.get(nid).copied().unwrap_or(0);
        if !body_val.outer.is_empty() {
            self.node_captured_pmask[nid] = self.node_captured_pmask[nid].join(body_val.outer);
        }
        if is_val_bind && let TaintNodeKey::Def(d) = self.nodes[nid].key {
            self.record_value_bind_taint(d, body_val.strip_param_masks());
        }
        if is_san {
            let out_t = declared_ret.unwrap_or(TaintSet::CLEAN);
            let sec = if in_cs && self.config.strict_cryptosafe_secrets {
                body_val.secret
            } else {
                extract_secret_subset(out_t, &self.lattice)
            };
            return TaintSummary {
                value_taint: out_t,
                domain_taint: TaintSet::CLEAN,
                secret_taint: sec,
                param_to_return_mask: 0,
                param_sink_mask: sink_mask,
                is_sanitizer: true,
                in_cryptosafe: in_cs,
                declared_return_taint: declared_ret,
                digest: zed_hash::Digest::ZERO,
            };
        }
        let val = body_val.val.join(declared_annot);
        let sec = body_val
            .secret
            .join(extract_secret_subset(val, &self.lattice));
        TaintSummary {
            value_taint: val,
            domain_taint: body_val.domain,
            secret_taint: sec,
            param_to_return_mask: body_val.param_mask,
            param_sink_mask: sink_mask,
            is_sanitizer: false,
            in_cryptosafe: in_cs,
            declared_return_taint: declared_ret,
            digest: zed_hash::Digest::ZERO,
        }
    }

    fn seed_param_locals(&mut self, nid: usize) -> FastHashMap<DefId, TaintVal> {
        let mut locals = FastHashMap::default();
        let lam_eid = match self.nodes[nid].key {
            TaintNodeKey::Lambda(e) => Some(e),
            _ => None,
        };
        let params: Vec<ParamTaintInfo> = self.nodes[nid].params.clone();
        for (idx, p) in params.iter().enumerate() {
            if let Some(d) = p.def_id {
                let mut base = p.declared_taint.unwrap_or(TaintSet::CLEAN);
                if let Some(e) = lam_eid
                    && let Some(&lt) = self.lambda_param_taint.get(&(e, idx))
                {
                    base = base.join(lt);
                }
                let sec = extract_secret_subset(base, &self.lattice);
                let tv = TaintVal::from_set(base, sec).with_param_bit(idx);
                locals.insert(d, tv);
                if self.record_flows {
                    if !matches!(self.nodes[nid].key, TaintNodeKey::ParamDefault(_)) {
                        self.record_def_outer_capture(
                            d,
                            OuterCaptures::single(nid as u32, param_bit(idx)),
                        );
                    }
                    if !base.is_clean() {
                        self.record_def_var_taint(d, tv.strip_param_masks());
                    }
                }
            }
        }
        locals
    }

    fn check_all_callables(
        &mut self,
        summaries: &[TaintSummary],
        expr_vals: &mut DenseMap<u32, TaintVal>,
        violations: &mut Vec<TaintViolation>,
    ) {
        for nid in 0..self.nodes.len() {
            if let TaintNodeKey::Lambda(e) | TaintNodeKey::ParamDefault(e) = self.nodes[nid].key
                && self.effects.is_branch_dead(e)
            {
                continue;
            }
            let in_cs = self.nodes[nid].in_cryptosafe;
            let body = self.nodes[nid].body;
            let extras = self.nodes[nid].extra_exprs.clone();
            if body.is_none() && extras.is_empty() {
                continue;
            }
            let prev_nid = self.cur_eval_nid;
            self.cur_eval_nid = Some(nid as u32);
            let mut locals = self.seed_param_locals(nid);
            let body_val = if let Some(b) = body {
                self.eval_expr_tree(
                    b,
                    in_cs,
                    summaries,
                    &mut locals,
                    expr_vals,
                    Some(violations),
                )
            } else {
                TaintVal::CLEAN
            };
            for extra in extras {
                let _ = self.eval_expr_tree(
                    extra,
                    in_cs,
                    summaries,
                    &mut locals,
                    expr_vals,
                    Some(violations),
                );
            }
            self.cur_eval_nid = prev_nid;
            let meta = &self.nodes[nid];
            if matches!(
                meta.key,
                TaintNodeKey::ParamDefault(_) | TaintNodeKey::StructFieldDefault(_, _)
            ) {
                self.check_default_declared_bound(nid, body_val, violations);
                continue;
            }
            if let Some(b) = body
                && !meta.is_sanitizer
                && let Some(max_ret) = meta.declared_ret_taint
            {
                let actual = body_val.effective();
                if !self.lattice.le(actual, max_ret) {
                    let body_span = self.ast.expr_span(b).unwrap_or(meta.span);
                    violations.push(make_return_violation(
                        &meta.name,
                        actual,
                        max_ret,
                        body_span,
                        meta.ret_span,
                        &self.lattice,
                    ));
                }
            }
        }
    }

    fn finish_table(
        self,
        summaries: Vec<TaintSummary>,
        expr_vals: DenseMap<u32, TaintVal>,
        violations: Vec<TaintViolation>,
        diags: DiagBag,
    ) -> TaintTable {
        let mut def_summaries = DenseMap::new();
        let mut lambda_summaries = DenseMap::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            let mut sum = summaries[nid];
            sum.digest = compute_taint_summary_digest(&sum, &self.lattice);
            match meta.key {
                TaintNodeKey::Def(d) => {
                    let _ = def_summaries.insert(d, sum);
                }
                TaintNodeKey::Lambda(e) => {
                    let _ = lambda_summaries.insert(e.0, sum);
                }
                TaintNodeKey::TopDecl(_)
                | TaintNodeKey::ParamDefault(_)
                | TaintNodeKey::StructFieldDefault(_, _) => {}
            }
        }
        for (&def_id, &tv) in &self.def_var_taint {
            if !def_summaries.contains_key(def_id) {
                let _ = def_summaries.insert(def_id, tv_to_summary(tv, &self.lattice));
            }
        }
        let mut expr_summaries = DenseMap::new();
        for (raw_eid, &tv) in expr_vals.iter() {
            let _ = expr_summaries.insert(raw_eid, tv_to_summary(tv, &self.lattice));
        }
        TaintTable {
            lattice: self.lattice,
            def_summaries,
            expr_summaries,
            lambda_summaries,
            sanitizers: self.sanitizers,
            violations,
            diags,
        }
    }
}
