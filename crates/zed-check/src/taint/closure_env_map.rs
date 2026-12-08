//! Field-sensitive returned-closure capture environments (`PathClosureEnv` and
//! `ClosureEnvMap`) and call-site indirectness classification (`R6-R8-U4`, `R6-R8-U5`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::outer_calls::{MAX_OUTER_DISPATCH_DEPTH, instantiate_slot};
use super::param_flow::ParamPathBind;
use super::path_map::IndexedPathMap;
use super::sink_nested::MAX_FIELD_PATH_DEPTH;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

const MAX_BINDINGS_PER_PATH: usize = 16;
const MAX_CARRIED_ENV_DEPTH: u8 = 4;

/// Single captured-owner binding (`owner_nid` -> mapped argument slots).
#[derive(Clone, PartialEq, Eq)]
pub(super) struct ClosureBinding {
    pub(super) owner: u32,
    pub(super) slots: Vec<MappedArgSlot>,
}

/// Field-sensitive closure capture environment for an expression, local, or
/// interprocedural callable return (`direct` = root value, `fields` = nested
/// struct/record field paths keyed via `O(1)` amortized [`IndexedPathMap`]).
#[derive(Clone, Default, PartialEq, Eq)]
pub(super) struct PathClosureEnv {
    pub(super) direct: Vec<ClosureBinding>,
    pub(super) fields: IndexedPathMap<ClosureBinding>,
}

impl PathClosureEnv {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.direct.is_empty() && self.fields.is_empty()
    }

    pub(super) fn binding_count(&self) -> usize {
        self.direct.len() + self.fields.iter().map(|(_, bs)| bs.len()).sum::<usize>()
    }

    pub(super) fn push_direct(&mut self, binding: ClosureBinding) -> bool {
        merge_one_binding(&mut self.direct, &binding)
    }

    pub(super) fn merge_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for b in &other.direct {
            changed |= merge_one_binding(&mut self.direct, b);
        }
        for (path, bs) in other.fields.iter() {
            changed |= merge_path_bindings(&mut self.fields, path, bs);
        }
        changed
    }

    pub(super) fn attach_under_path(&mut self, prefix: &[SymId], child: &Self) -> bool {
        if prefix.is_empty() {
            return self.merge_from(child);
        }
        if prefix.len() > MAX_FIELD_PATH_DEPTH {
            return false;
        }
        let mut changed = false;
        if !child.direct.is_empty() {
            changed |= merge_path_bindings(&mut self.fields, prefix, &child.direct);
        }
        for (sub, bs) in child.fields.iter() {
            if prefix.len() + sub.len() <= MAX_FIELD_PATH_DEPTH {
                let mut full = Vec::with_capacity(prefix.len() + sub.len());
                full.extend_from_slice(prefix);
                full.extend_from_slice(sub);
                changed |= merge_path_bindings(&mut self.fields, &full, bs);
            }
        }
        changed
    }

    pub(super) fn project_path(&self, path: &[SymId]) -> Self {
        if path.is_empty() {
            return self.clone();
        }
        let mut out = Self::default();
        for (p, bs) in self.fields.iter() {
            if p.as_slice() == path {
                for b in bs {
                    merge_one_binding(&mut out.direct, b);
                }
            } else if p.starts_with(path) {
                merge_path_bindings(&mut out.fields, &p[path.len()..], bs);
            }
        }
        out
    }

    pub(super) fn filter_excluded(&self, excluded: &[Vec<SymId>]) -> Self {
        if excluded.is_empty() {
            return self.clone();
        }
        let keep = |p: &[SymId]| {
            !excluded
                .iter()
                .any(|ex| !ex.is_empty() && p.starts_with(ex))
        };
        let entries = self
            .fields
            .iter()
            .filter(|(p, _)| keep(p))
            .map(|(p, bs)| (p.clone(), bs.clone()))
            .collect();
        Self {
            direct: self.direct.clone(),
            fields: IndexedPathMap::from_entries(entries),
        }
    }

    /// Instantiates a stored callee-return [`PathClosureEnv`] against caller
    /// argument slots, stripping callee-local `param_mask` bits so they never
    /// leak into the caller's parameter namespace (`R6-R8-U4`).
    pub(super) fn instantiate_with_slots(&self, callee_slots: &[MappedArgSlot], depth: u8) -> Self {
        self.instantiate_with_slots_filtered(callee_slots, depth, |_| true)
    }

    pub(super) fn instantiate_with_slots_filtered(
        &self,
        callee_slots: &[MappedArgSlot],
        depth: u8,
        keep: impl Fn(&ClosureBinding) -> bool,
    ) -> Self {
        if self.is_empty() || depth >= MAX_CARRIED_ENV_DEPTH {
            return Self::default();
        }
        let map_binding = |b: &ClosureBinding| ClosureBinding {
            owner: b.owner,
            slots: b
                .slots
                .iter()
                .map(|s| instantiate_slot(s, callee_slots, depth))
                .collect(),
        };
        let direct = self
            .direct
            .iter()
            .filter(|b| keep(b))
            .map(map_binding)
            .collect();
        let entries = self
            .fields
            .iter()
            .filter_map(|(p, bs)| {
                let mapped: Vec<ClosureBinding> =
                    bs.iter().filter(|b| keep(b)).map(map_binding).collect();
                (!mapped.is_empty()).then(|| (p.clone(), mapped))
            })
            .collect();
        Self {
            direct,
            fields: IndexedPathMap::from_entries(entries),
        }
    }
}

fn slots_same_origin(a: &[MappedArgSlot], b: &[MappedArgSlot]) -> bool {
    a.len() == b.len()
        && a.iter().zip(b).all(|(x, y)| {
            x.expr == y.expr
                && x.pun_def == y.pun_def
                && x.src_path == y.src_path
                && x.carried_env == y.carried_env
        })
}

fn merge_one_binding(dst: &mut Vec<ClosureBinding>, src: &ClosureBinding) -> bool {
    if let Some(cur) = dst
        .iter_mut()
        .find(|b| b.owner == src.owner && slots_same_origin(&b.slots, &src.slots))
    {
        let mut changed = false;
        for (c, n) in cur.slots.iter_mut().zip(&src.slots) {
            let joined = c.val.join(n.val);
            if joined != c.val {
                c.val = joined;
                changed = true;
            }
        }
        return changed;
    }
    if dst.len() >= MAX_BINDINGS_PER_PATH {
        return false;
    }
    dst.push(src.clone());
    true
}

fn merge_path_bindings(
    dst: &mut IndexedPathMap<ClosureBinding>,
    path: &[SymId],
    src: &[ClosureBinding],
) -> bool {
    if src.is_empty() || path.len() > MAX_FIELD_PATH_DEPTH {
        return false;
    }
    if let Some(existing) = dst.get(path)
        && existing.len() >= MAX_BINDINGS_PER_PATH
    {
        return false;
    }
    dst.merge_one(path, src)
}

/// Per-evaluation field-sensitive capture environment map for returned closures
/// and struct defaults (`R6-R8-U4`).
#[derive(Default)]
pub(super) struct ClosureEnvMap {
    pub(super) expr_env: FastHashMap<u32, PathClosureEnv>,
    pub(super) local_env: FastHashMap<DefId, PathClosureEnv>,
}

impl ClosureEnvMap {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.expr_env.is_empty() && self.local_env.is_empty()
    }

    pub(super) fn push_expr_binding(&mut self, eid: ExprId, owner: u32, slots: Vec<MappedArgSlot>) {
        self.expr_env
            .entry(eid.0)
            .or_default()
            .push_direct(ClosureBinding { owner, slots });
    }

    pub(super) fn push_expr_field_binding(
        &mut self,
        eid: ExprId,
        field: SymId,
        owner: u32,
        slots: Vec<MappedArgSlot>,
    ) {
        let mut child = PathClosureEnv::default();
        child.push_direct(ClosureBinding { owner, slots });
        self.expr_env
            .entry(eid.0)
            .or_default()
            .attach_under_path(&[field], &child);
    }

    pub(super) fn merge_expr_env(&mut self, eid: ExprId, env: &PathClosureEnv) {
        if !env.is_empty() {
            self.expr_env.entry(eid.0).or_default().merge_from(env);
        }
    }

    pub(super) fn attach_expr_field_env(
        &mut self,
        eid: ExprId,
        path: &[SymId],
        child: &PathClosureEnv,
    ) {
        if !child.is_empty() {
            self.expr_env
                .entry(eid.0)
                .or_default()
                .attach_under_path(path, child);
        }
    }

    pub(super) fn get_def<'a>(
        &'a self,
        def_id: DefId,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &'a [PathClosureEnv],
    ) -> Option<&'a PathClosureEnv> {
        self.local_env.get(&def_id).or_else(|| {
            value_bind_nodes
                .get(&def_id)
                .and_then(|&vnid| node_ret_closure_env.get(vnid as usize))
                .filter(|e| !e.is_empty())
        })
    }

    pub(super) fn get_expr_or_def<'a>(
        &'a self,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &'a [PathClosureEnv],
    ) -> Option<&'a PathClosureEnv> {
        if let Some(e) = expr {
            self.expr_env.get(&e.0)
        } else if let Some(d) = pun_def {
            self.get_def(d, value_bind_nodes, node_ret_closure_env)
        } else {
            None
        }
    }

    pub(super) fn copy_expr_to_expr(&mut self, from: ExprId, to: ExprId) {
        if let Some(env) = self.expr_env.get(&from.0).cloned()
            && !env.is_empty()
        {
            self.expr_env.entry(to.0).or_default().merge_from(&env);
        }
    }

    pub(super) fn copy_expr_to_local(&mut self, from: ExprId, to: DefId) {
        if let Some(env) = self.expr_env.get(&from.0).cloned()
            && !env.is_empty()
        {
            self.local_env.entry(to).or_default().merge_from(&env);
        }
    }

    pub(super) fn copy_local_to_expr(&mut self, from: DefId, to: ExprId) {
        if let Some(env) = self.local_env.get(&from).cloned()
            && !env.is_empty()
        {
            self.expr_env.entry(to.0).or_default().merge_from(&env);
        }
    }
}

impl TaintBuilder<'_> {
    pub(super) fn lookup_closure_env<'a>(
        &'a self,
        closure_envs: &'a ClosureEnvMap,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
    ) -> Option<&'a PathClosureEnv> {
        closure_envs.get_expr_or_def(
            expr,
            pun_def,
            &self.value_bind_nodes,
            &self.node_ret_closure_env,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches a single resolved callable target with its contract, outer/inner HOF calls, and closure env"
    )]
    pub(super) fn dispatch_param_fn_target(
        &mut self,
        tid: usize,
        fn_slot: &MappedArgSlot,
        slot_env_proj: Option<&PathClosureEnv>,
        labels: &[Option<SymId>],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        self.check_hof_target_contract(
            tid,
            labels,
            resolved_args,
            summaries,
            violations.as_deref_mut(),
        );
        let mut cb_ret = self.dispatch_param_fn_nested_calls(
            tid,
            fn_slot,
            slot_env_proj,
            resolved_args,
            flows_ret,
            in_cs,
            summaries,
            param_paths,
            expr_vals,
            closure_envs,
            depth,
            violations,
        );
        if flows_ret {
            cb_ret = cb_ret.join(self.eval_hof_callback_ret_val(
                tid,
                fn_slot.expr,
                slot_env_proj,
                fn_slot.val,
                labels,
                resolved_args,
                in_cs,
                summaries,
                closure_envs,
            ));
        }
        cb_ret
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches nested outer-captured and inner param-fn calls for a resolved HOF target"
    )]
    fn dispatch_param_fn_nested_calls(
        &mut self,
        tid: usize,
        fn_slot: &MappedArgSlot,
        slot_env_proj: Option<&PathClosureEnv>,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let has_outer = self
            .node_outer_param_fn_calls
            .get(tid)
            .is_some_and(|v| !v.is_empty());
        let has_inner = depth < MAX_OUTER_DISPATCH_DEPTH
            && self
                .node_param_fn_calls
                .get(tid)
                .is_some_and(|v| !v.is_empty());
        if !has_outer && !has_inner {
            return TaintVal::CLEAN;
        }
        let cb_slots = build_resolved_cb_slots(resolved_args, closure_envs);
        let mut out = TaintVal::CLEAN;
        if has_outer {
            let outer_ret = self.apply_callee_outer_param_calls(
                tid,
                fn_slot.expr,
                slot_env_proj,
                &cb_slots,
                fn_slot.span,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                depth + 1,
                violations.as_deref_mut(),
            );
            if flows_ret {
                out = out.join(outer_ret);
            }
        }
        if has_inner {
            let inner_calls = self.node_param_fn_calls[tid].clone();
            let tsum = summaries[tid];
            for ic in inner_calls {
                let iret = self.dispatch_param_fn_call_at(
                    &ic,
                    &cb_slots,
                    flows_ret && tsum.param_flows_to_return(ic.fn_param),
                    in_cs,
                    summaries,
                    param_paths,
                    expr_vals,
                    closure_envs,
                    depth + 1,
                    violations.as_deref_mut(),
                );
                if flows_ret {
                    out = out.join(iret);
                }
            }
        }
        out
    }
}

fn build_resolved_cb_slots(
    resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
    closure_envs: &ClosureEnvMap,
) -> Vec<MappedArgSlot> {
    resolved_args
        .iter()
        .map(|&(_, tv, ex, sp)| MappedArgSlot {
            expr: ex,
            pun_def: None,
            src_path: Vec::new(),
            val: tv,
            span: sp,
            carried_env: ex
                .and_then(|e| closure_envs.expr_env.get(&e.0))
                .filter(|ce| !ce.is_empty())
                .map(|ce| Box::new(ce.clone())),
        })
        .collect()
}
