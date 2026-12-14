//! Transitive call-site specialization engine: Level-1 `(DefId, SpecKey)`
//! memoization, active-stack recursive knot-tying, loop-invariant-preserving
//! parameter widening, `K_spec` & `StageLimits(W, M)` sound base fallbacks,
//! `CompileDag` `PeSpecialize` node wiring, and `O(V + E)` Tarjan SCC
//! specialized effect/fact fixpoint solving.

#![forbid(unsafe_code)]

use zed_check::TypedUnit;
use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId};
use zed_zir::ConstVal;

use crate::ast_walk::unwrap_decl_id;
use crate::dag::{CompileDag, CompileNodeId, EdgeKind};
use crate::eval_r1::PureFnTable;
use crate::spec::const_eval::SpecBudget;
use crate::spec::crypto::scan_crypto_info;
use crate::spec::eval::{EvalBodyOut, EvalEnv, LiveCallSite, eval_specialized_body};
use crate::spec::loop_guard::widen_self_varying_loop_args;
use crate::spec::mask::{collect_unit_fns, compute_spec_masks, index_binders};
use crate::spec::{
    SpecArg, SpecConfig, SpecFallbackReason, SpecId, SpecKey, SpecMask, SpecOutcome,
    SpecializedUnit, compute_spec_key,
};

struct ActiveFrame {
    def: DefId,
    key: SpecKey,
    args: Vec<SpecArg>,
    spec_id: SpecId,
}

enum WorkItem {
    PopActive,
    ResolveCall {
        caller_spec: Option<SpecId>,
        caller_fn: Option<usize>,
        caller_dag: Option<CompileNodeId>,
        call: LiveCallSite,
    },
}

#[derive(Clone)]
pub(super) struct ResolvedCallEdge {
    pub(super) call_expr: ExprId,
    pub(super) target: SpecId,
    pub(super) unpruned: bool,
    pub(super) has_param_arg: bool,
    pub(super) has_opaque_cb_arg: bool,
    pub(super) live_cb_effects: ExternalEffects,
    pub(super) live_cb_facts: FactSummary,
}

pub(super) struct SpecEngine<'a> {
    pub(super) env: EvalEnv<'a>,
    raw_decls: FastHashMap<DefId, DeclId>,
    pub(super) masks: FastHashMap<DefId, SpecMask>,
    pub(super) dag: &'a mut CompileDag,
    pub(super) fn_sig_nodes: Option<&'a FastHashMap<DefId, CompileNodeId>>,
    pub(super) config: SpecConfig,
    pub(super) budget: SpecBudget,
    env_consts: FastHashMap<DefId, ConstVal>,
    env_closures: FastHashMap<DefId, DefId>,
    pub(super) specs: Vec<SpecOutcome>,
    pub(super) spec_sanitizers: Vec<bool>,
    pub(super) spec_dyn_indirect: Vec<bool>,
    pub(super) spec_call_edges: Vec<Vec<ResolvedCallEdge>>,
    pub(super) key_to_spec: FastHashMap<SpecKey, SpecId>,
    pub(super) clone_counts: FastHashMap<DefId, usize>,
    pub(super) callsite_targets: FastHashMap<(Option<SpecId>, ExprId), SpecId>,
    pub(super) base_scanned: Vec<bool>,
    pub(super) base_direct: Vec<Option<EvalBodyOut>>,
    pub(super) base_live_callees: Vec<Vec<ResolvedCallEdge>>,
    pub(super) escaped_unit_fns: FastHashSet<DefId>,
    active_stack: Vec<ActiveFrame>,
    pub(super) fallbacks: Vec<(DefId, SpecFallbackReason)>,
    pub(super) spec_nodes_spawned: usize,
}

#[expect(
    clippy::too_many_arguments,
    reason = "specialization driver threads AST, decls, resolved, typed, known consts, pure table, interner, DAG, sig map, and config"
)]
pub(super) fn run_specialize_unit(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    known_consts: &FastHashMap<DefId, ConstVal>,
    pure_fns: &PureFnTable,
    interner: &Interner,
    dag: &mut CompileDag,
    fn_sig_nodes: Option<&FastHashMap<DefId, CompileNodeId>>,
    config: SpecConfig,
) -> SpecializedUnit {
    let binders = index_binders(resolved);
    let (fns, fn_by_def) = collect_unit_fns(ast, top_decls, resolved, &binders);
    let masks = compute_spec_masks(ast, top_decls, resolved, interner);
    let crypto = scan_crypto_info(ast, top_decls, resolved, interner, &binders);
    let raw_decls = collect_raw_decls(ast, top_decls, resolved);
    let fn_count = fns.len();

    let mut eng = SpecEngine {
        env: EvalEnv {
            ast,
            resolved,
            typed,
            pure_fns,
            interner,
            binders: &binders,
            fns: &fns,
            fn_by_def: &fn_by_def,
            crypto: &crypto,
        },
        raw_decls,
        masks,
        dag,
        fn_sig_nodes,
        config,
        budget: SpecBudget::new(config.limits),
        env_consts: known_consts.clone(),
        env_closures: FastHashMap::default(),
        specs: Vec::new(),
        spec_sanitizers: Vec::new(),
        spec_dyn_indirect: Vec::new(),
        spec_call_edges: Vec::new(),
        key_to_spec: FastHashMap::default(),
        clone_counts: FastHashMap::default(),
        callsite_targets: FastHashMap::default(),
        base_scanned: vec![false; fn_count],
        base_direct: vec![None; fn_count],
        base_live_callees: vec![Vec::new(); fn_count],
        escaped_unit_fns: FastHashSet::default(),
        active_stack: Vec::new(),
        fallbacks: Vec::new(),
        spec_nodes_spawned: 0,
    };
    eng.seed_and_specialize_roots(top_decls);
    eng.solve_specialized_effects()
}

fn collect_raw_decls(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
) -> FastHashMap<DefId, DeclId> {
    let mut map = FastHashMap::default();
    for &raw_id in top_decls {
        let inner = unwrap_decl_id(ast, raw_id);
        if let Some(d) = resolved.decl_def(inner) {
            map.insert(d, raw_id);
        }
    }
    map
}

impl SpecEngine<'_> {
    fn scan_base_fn(&mut self, start_fi: usize, work: &mut Vec<WorkItem>) {
        if self.base_scanned[start_fi] {
            return;
        }
        let mut pending = vec![start_fi];
        self.drain_base_scans(&mut pending, work);
    }

    fn record_escaped_fns(&mut self, escaped: Vec<DefId>, work: &mut Vec<WorkItem>) {
        let mut pending = Vec::new();
        self.enqueue_escaped_fns(escaped, &mut pending);
        self.drain_base_scans(&mut pending, work);
    }

    fn enqueue_escaped_fns(&mut self, escaped: Vec<DefId>, pending: &mut Vec<usize>) {
        let mut newly_added = Vec::new();
        for d in escaped {
            if self.escaped_unit_fns.insert(d)
                && let Some(&efi) = self.env.fn_by_def.get(&d)
                && !self.base_scanned[efi]
            {
                newly_added.push(efi);
            }
        }
        pending.extend(newly_added.into_iter().rev());
    }

    fn drain_base_scans(&mut self, pending: &mut Vec<usize>, work: &mut Vec<WorkItem>) {
        while let Some(fi) = pending.pop() {
            if self.base_scanned[fi] {
                continue;
            }
            self.base_scanned[fi] = true;
            let info = &self.env.fns[fi];
            let raw_decl = self.raw_decls.get(&info.def).copied();
            let mut body_out = eval_specialized_body(
                &self.env,
                raw_decl,
                Some(info),
                &[],
                info.body,
                &mut self.env_consts,
                &mut self.env_closures,
                &mut self.budget,
            );
            if let Some(reason) = body_out.limit_hit {
                self.fallbacks.push((info.def, reason));
            }
            let escaped = std::mem::take(&mut body_out.escaped_unit_fns);
            let calls = std::mem::take(&mut body_out.live_calls);
            for call in calls.into_iter().rev() {
                work.push(WorkItem::ResolveCall {
                    caller_spec: None,
                    caller_fn: Some(fi),
                    caller_dag: None,
                    call,
                });
            }
            self.base_direct[fi] = Some(body_out);
            self.enqueue_escaped_fns(escaped, pending);
        }
    }

    fn seed_and_specialize_roots(&mut self, top_decls: &[DeclId]) {
        let in_deg = self.compute_fn_in_degrees(top_decls);
        let mut work = Vec::new();
        // Push in reverse source order so LIFO `work.pop()` processes root calls
        // in canonical forward declaration order (`K_spec` & `StageLimits` deterministic).
        for &raw_id in top_decls.iter().rev() {
            let inner = unwrap_decl_id(self.env.ast, raw_id);
            let root_expr = match self.env.ast.decl(inner) {
                Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::Push { value, .. }) => {
                    *value
                }
                _ => continue,
            };
            let body_out = eval_specialized_body(
                &self.env,
                Some(raw_id),
                None,
                &[],
                root_expr,
                &mut self.env_consts,
                &mut self.env_closures,
                &mut self.budget,
            );
            if let Some(reason) = body_out.limit_hit {
                let def = self.env.resolved.decl_def(inner).unwrap_or(DefId(0));
                self.fallbacks.push((def, reason));
            }
            self.record_escaped_fns(body_out.escaped_unit_fns, &mut work);
            for call in body_out.live_calls.into_iter().rev() {
                work.push(WorkItem::ResolveCall {
                    caller_spec: None,
                    caller_fn: None,
                    caller_dag: None,
                    call,
                });
            }
        }
        for fi in (0..self.env.fns.len()).rev() {
            let def = self.env.fns[fi].def;
            let is_empty_mask = self.masks.get(&def).is_none_or(SpecMask::is_empty);
            if is_empty_mask || in_deg[fi] == 0 {
                self.scan_base_fn(fi, &mut work);
            }
        }
        self.drain_worklist(work);
    }

    fn drain_worklist(&mut self, mut work: Vec<WorkItem>) {
        while let Some(item) = work.pop() {
            match item {
                WorkItem::PopActive => {
                    self.active_stack.pop();
                }
                WorkItem::ResolveCall {
                    caller_spec,
                    caller_fn,
                    caller_dag,
                    call,
                } => {
                    let target = self.resolve_or_spawn_call(call.callee_def, &call.args, &mut work);
                    if let SpecId::Base(d) = target
                        && let Some(&tfi) = self.env.fn_by_def.get(&d)
                    {
                        self.scan_base_fn(tfi, &mut work);
                    }
                    self.callsite_targets
                        .insert((caller_spec, call.call_expr), target);
                    let edge = ResolvedCallEdge {
                        call_expr: call.call_expr,
                        target,
                        unpruned: call.unpruned,
                        has_param_arg: call.has_param_arg,
                        has_opaque_cb_arg: call.has_opaque_cb_arg,
                        live_cb_effects: call.live_cb_effects,
                        live_cb_facts: call.live_cb_facts,
                    };
                    match caller_spec {
                        Some(SpecId::Clone(ci)) => {
                            if let Some(spec) = self.specs.get_mut(ci as usize) {
                                spec.live_callees.push((edge.call_expr, target));
                            }
                            if let Some(edges) = self.spec_call_edges.get_mut(ci as usize) {
                                edges.push(edge);
                            }
                            if let (Some(p_dag), SpecId::Clone(ti)) = (caller_dag, target)
                                && let Some(c_dag) = self.specs.get(ti as usize).map(|s| s.dag_node)
                                && c_dag != p_dag
                            {
                                self.dag.add_edge(c_dag, p_dag, EdgeKind::DynamicDemand);
                            }
                        }
                        _ => {
                            if let Some(fi) = caller_fn {
                                self.base_live_callees[fi].push(edge);
                            }
                        }
                    }
                }
            }
        }
    }

    fn resolve_or_spawn_call(
        &mut self,
        callee_def: DefId,
        raw_args: &[SpecArg],
        work: &mut Vec<WorkItem>,
    ) -> SpecId {
        let Some(mask) = self.masks.get(&callee_def) else {
            return SpecId::Base(callee_def);
        };
        if mask.is_empty() {
            return SpecId::Base(callee_def);
        }
        let mut proj = mask.project(raw_args);
        widen_self_varying_loop_args(&self.env, callee_def, raw_args, &mut proj);
        if proj.iter().all(SpecArg::is_dynamic) {
            return SpecId::Base(callee_def);
        }
        let mut key = compute_spec_key(callee_def, &proj, self.env.interner);
        if let Some(&existing) = self.key_to_spec.get(&key) {
            self.mark_knot_if_active(key);
            return existing;
        }
        let mut widened_params = Vec::new();
        if let Some(resolved) =
            self.check_active_stack(callee_def, &mut proj, &mut key, &mut widened_params)
        {
            return resolved;
        }
        if let Some(reason) = self.check_caps_and_charge(callee_def, &proj) {
            self.fallbacks.push((callee_def, reason));
            return SpecId::Base(callee_def);
        }
        self.spawn_clone(callee_def, key, proj, widened_params, work)
    }

    fn mark_knot_if_active(&mut self, key: SpecKey) {
        if let Some(frame) = self.active_stack.iter().rev().find(|f| f.key == key)
            && let SpecId::Clone(ci) = frame.spec_id
            && let Some(spec) = self.specs.get_mut(ci as usize)
        {
            spec.knot_tied = true;
        }
    }

    fn check_active_stack(
        &mut self,
        callee_def: DefId,
        proj: &mut [SpecArg],
        key: &mut SpecKey,
        widened_params: &mut Vec<usize>,
    ) -> Option<SpecId> {
        if let Some(frame) = self.active_stack.iter().rev().find(|f| f.key == *key) {
            if let SpecId::Clone(ci) = frame.spec_id
                && let Some(spec) = self.specs.get_mut(ci as usize)
            {
                spec.knot_tied = true;
            }
            return Some(frame.spec_id);
        }
        let same_depth = self
            .active_stack
            .iter()
            .filter(|f| f.def == callee_def)
            .count();
        if same_depth == 0 || same_depth <= self.config.d_spec {
            return None;
        }
        let anc_args = self
            .active_stack
            .iter()
            .rev()
            .find(|f| f.def == callee_def)
            .map(|f| f.args.clone())?;
        for (idx, slot) in proj.iter_mut().enumerate() {
            let anc = anc_args.get(idx).unwrap_or(&SpecArg::Dynamic);
            if *slot != *anc && !slot.is_dynamic() {
                *slot = SpecArg::Dynamic;
                widened_params.push(idx);
            }
        }
        if proj.iter().all(SpecArg::is_dynamic) {
            self.fallbacks
                .push((callee_def, SpecFallbackReason::WidenedToBase));
            return Some(SpecId::Base(callee_def));
        }
        *key = compute_spec_key(callee_def, proj, self.env.interner);
        if let Some(&existing) = self.key_to_spec.get(key) {
            self.mark_knot_if_active(*key);
            return Some(existing);
        }
        None
    }

    fn spawn_clone(
        &mut self,
        callee_def: DefId,
        key: SpecKey,
        proj: Vec<SpecArg>,
        widened_params: Vec<usize>,
        work: &mut Vec<WorkItem>,
    ) -> SpecId {
        let Some(&fi) = self.env.fn_by_def.get(&callee_def) else {
            return SpecId::Base(callee_def);
        };
        let info = &self.env.fns[fi];
        let clone_idx = self.specs.len() as u32;
        let spec_id = SpecId::Clone(clone_idx);
        let dag_node = self.add_spec_dag_node(callee_def, info.decl, key, clone_idx);
        *self.clone_counts.entry(callee_def).or_insert(0) += 1;
        self.spec_nodes_spawned += 1;
        self.key_to_spec.insert(key, spec_id);

        let raw_decl = self.raw_decls.get(&callee_def).copied();
        let body_out = eval_specialized_body(
            &self.env,
            raw_decl,
            Some(info),
            &proj,
            info.body,
            &mut self.env_consts,
            &mut self.env_closures,
            &mut self.budget,
        );
        if let Some(reason) = body_out.limit_hit {
            return self.record_limit_fallback_clone(
                callee_def,
                spec_id,
                key,
                dag_node,
                proj,
                widened_params,
                reason,
            );
        }

        self.record_escaped_fns(body_out.escaped_unit_fns, work);
        let live_calls = body_out.live_calls;
        self.spec_sanitizers.push(body_out.is_sanitizer);
        self.spec_dyn_indirect
            .push(body_out.has_dynamic_indirect_call);
        self.spec_call_edges.push(Vec::new());
        self.specs.push(SpecOutcome {
            id: spec_id,
            def: callee_def,
            key,
            dag_node,
            projected_args: proj.clone(),
            dead_branches: body_out.dead_branches,
            live_callees: Vec::new(),
            effects: body_out.direct_effects,
            facts: body_out.direct_facts,
            widened_params,
            knot_tied: false,
        });
        self.active_stack.push(ActiveFrame {
            def: callee_def,
            key,
            args: proj,
            spec_id,
        });
        work.push(WorkItem::PopActive);
        for call in live_calls.into_iter().rev() {
            work.push(WorkItem::ResolveCall {
                caller_spec: Some(spec_id),
                caller_fn: None,
                caller_dag: Some(dag_node),
                call,
            });
        }
        spec_id
    }
}
