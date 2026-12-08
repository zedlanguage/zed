//! Per-evaluation returned-closure capture environments (`ClosureEnvMap`),
//! collection-HOF parameter-callback recording (`R6-R7-U5`), and synthetic
//! HOF callback slot builders.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, Stmt};

use super::analyze::TaintBuilder;
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::{ParamPathBind, collection_hof_synth_args, is_collection_cb_pos};
use super::sink_unresolved::{MappedArgSlot, resolve_pun_def};
use super::transfer::TaintVal;

/// Argument inside a recorded call to a captured outer callable parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) outer: OuterCaptures,
    pub(super) taint: TaintSet,
}

/// Recorded inner call to `fn_param`/`field_path` of enclosing `owner_nid` (`R6-R7-U5`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCall {
    pub(super) owner_nid: u32,
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<OuterParamFnCallArg>,
}

pub(super) fn strip_outer_owner(outer: &mut OuterCaptures, owner_nid: u32) {
    for slot in &mut outer.slots {
        if matches!(*slot, Some((o, _)) if o == owner_nid) {
            *slot = None;
        }
    }
}

pub(super) fn same_outer_call_shape(a: &OuterParamFnCall, b: &OuterParamFnCall) -> bool {
    a.owner_nid == b.owner_nid
        && a.fn_param == b.fn_param
        && a.field_path == b.field_path
        && a.args.len() == b.args.len()
        && a.args
            .iter()
            .zip(&b.args)
            .all(|(x, y)| x.label == y.label && x.param_mask == y.param_mask && x.outer == y.outer)
}

pub(super) enum HofCallback {
    Node {
        nid: usize,
        lam_eid: Option<ExprId>,
        arg_span: Span,
    },
    Sink {
        name: String,
        span: Span,
    },
}

pub(super) fn instantiate_outer_arg(
    arg: &OuterParamFnCallArg,
    callee_slots: &[MappedArgSlot],
    env: Option<&[(u32, Vec<MappedArgSlot>)]>,
    cur_nid: Option<u32>,
    default_span: Span,
) -> (Option<SymId>, TaintVal, Option<ExprId>, Span) {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut expr = None;
    let mut span = default_span;
    for (p, slot) in callee_slots.iter().enumerate() {
        if (arg.param_mask >> p.min(63)) & 1 != 0 {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    let (matched, rem) = arg.outer.split_for_caller(cur_nid);
    tv.param_mask |= matched;
    if let Some(entries) = env {
        for (owner, mask) in rem.slots.into_iter().flatten() {
            let mut matched_any = false;
            for (_, owner_slots) in entries.iter().filter(|(o, _)| *o == owner) {
                matched_any = true;
                for (p, slot) in owner_slots.iter().enumerate() {
                    if (mask >> p.min(63)) & 1 != 0 {
                        tv = tv.join(slot.val);
                        if expr.is_none() {
                            expr = slot.expr;
                            span = slot.span;
                        }
                    }
                }
            }
            if !matched_any {
                tv.outer = tv.outer.add_owner(owner, mask);
            }
        }
        tv.outer.saturated |= rem.saturated;
    } else {
        tv.outer = tv.outer.join(rem);
    }
    (arg.label, tv, expr, span)
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) taint: TaintSet,
}

/// Recorded call through parameter `fn_param` (or nested `field_path`, `O-B6`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCall {
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<ParamFnCallArg>,
}

/// Per-evaluation capture environment map for returned closures & struct defaults.
#[derive(Default)]
pub(super) struct ClosureEnvMap {
    pub(super) expr_env: FastHashMap<u32, Vec<(u32, Vec<MappedArgSlot>)>>,
    pub(super) local_env: FastHashMap<DefId, Vec<(u32, Vec<MappedArgSlot>)>>,
}

impl ClosureEnvMap {
    pub(super) fn push_expr_binding(&mut self, eid: ExprId, owner: u32, slots: Vec<MappedArgSlot>) {
        merge_one_closure_entry(self.expr_env.entry(eid.0).or_default(), owner, &slots);
    }

    pub(super) fn copy_expr_to_expr(&mut self, from: ExprId, to: ExprId) {
        if let Some(items) = self.expr_env.get(&from.0).cloned() {
            merge_closure_entries(self.expr_env.entry(to.0).or_default(), &items);
        }
    }

    pub(super) fn copy_expr_to_local(&mut self, from: ExprId, to: DefId) {
        if let Some(items) = self.expr_env.get(&from.0).cloned() {
            merge_closure_entries(self.local_env.entry(to).or_default(), &items);
        }
    }

    pub(super) fn copy_local_to_expr(&mut self, from: DefId, to: ExprId) {
        if let Some(items) = self.local_env.get(&from).cloned() {
            merge_closure_entries(self.expr_env.entry(to.0).or_default(), &items);
        }
    }

    /// Propagates closure capture environments across non-call expressions
    /// (`Name`, `Field`, `If`, `Match`, `Else`, `Block`, `With`, `Record`, etc.)
    /// with an `O(1)` empty fast path.
    pub(super) fn propagate_non_call(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        eid: ExprId,
    ) {
        if self.expr_env.is_empty() && self.local_env.is_empty() {
            return;
        }
        let Some(expr) = ast.expr(eid) else {
            return;
        };
        match expr {
            Expr::Name(_) => {
                if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
                    self.copy_local_to_expr(*d, eid);
                }
            }
            Expr::Field { receiver, .. }
            | Expr::SafeField { receiver, .. }
            | Expr::Annotated { expr: receiver, .. }
            | Expr::WithFacet { base: receiver, .. }
            | Expr::Unary {
                operand: receiver, ..
            }
            | Expr::Index { receiver, .. } => self.copy_expr_to_expr(*receiver, eid),
            _ => self.propagate_compound(ast, resolved, eid, expr),
        }
    }

    fn propagate_compound(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        eid: ExprId,
        expr: &Expr,
    ) {
        match expr {
            Expr::With { base, updates } => {
                self.copy_expr_to_expr(*base, eid);
                for u in updates {
                    self.copy_expr_to_expr(u.value, eid);
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.copy_expr_to_expr(*then_branch, eid);
                if let Some(eb) = else_branch {
                    self.copy_expr_to_expr(*eb, eid);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    self.copy_expr_to_expr(arm.body, eid);
                }
            }
            Expr::Else { expr: inner, arms } => {
                self.copy_expr_to_expr(*inner, eid);
                for arm in arms {
                    self.copy_expr_to_expr(arm.body, eid);
                }
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    self.copy_expr_to_expr(*t, eid);
                }
                for &sid in stmts {
                    if let Some(Stmt::Return(es)) = ast.stmt(sid) {
                        for &re in es {
                            self.copy_expr_to_expr(re, eid);
                        }
                    }
                }
            }
            Expr::Tuple(xs) | Expr::Array(xs) => {
                for &x in xs {
                    self.copy_expr_to_expr(x, eid);
                }
            }
            Expr::Record(fs) => {
                for (pos, f) in fs.iter().enumerate() {
                    if let Some(v) = f.value {
                        self.copy_expr_to_expr(v, eid);
                    } else if let Some(Resolution::Single(d)) =
                        resolved.record_field_pun_resolution(eid, pos)
                    {
                        self.copy_local_to_expr(*d, eid);
                    }
                }
            }
            _ => {}
        }
    }
}

fn slots_same_origin(a: &[MappedArgSlot], b: &[MappedArgSlot]) -> bool {
    a.len() == b.len()
        && a.iter()
            .zip(b)
            .all(|(x, y)| x.expr == y.expr && x.pun_def == y.pun_def && x.src_path == y.src_path)
}

fn merge_one_closure_entry(
    dst: &mut Vec<(u32, Vec<MappedArgSlot>)>,
    owner: u32,
    slots: &[MappedArgSlot],
) {
    if let Some((_, cur)) = dst
        .iter_mut()
        .find(|(o, s)| *o == owner && slots_same_origin(s, slots))
    {
        for (c, n) in cur.iter_mut().zip(slots) {
            c.val = c.val.join(n.val);
        }
    } else {
        dst.push((owner, slots.to_vec()));
    }
}

fn merge_closure_entries(
    dst: &mut Vec<(u32, Vec<MappedArgSlot>)>,
    src: &[(u32, Vec<MappedArgSlot>)],
) {
    for (owner, slots) in src {
        merge_one_closure_entry(dst, *owner, slots);
    }
}

pub(super) fn synth_hof_slots(
    mname: &str,
    recv_val: TaintVal,
    extra_val: TaintVal,
    span: Span,
) -> Vec<MappedArgSlot> {
    let elem = TaintVal {
        val: recv_val.val,
        domain: TaintSet::CLEAN,
        secret: recv_val.secret,
        param_mask: recv_val.param_mask,
        outer: recv_val.outer,
    };
    let mk = |val: TaintVal| MappedArgSlot {
        expr: None,
        pun_def: None,
        src_path: Vec::new(),
        val,
        span,
    };
    match mname {
        "fold" | "foldl" | "scan" => vec![mk(extra_val), mk(elem), mk(elem)],
        "foldr" => vec![mk(elem), mk(extra_val), mk(elem.join(extra_val))],
        _ => vec![mk(elem), mk(elem)],
    }
}

type LocalParamAccessList = Vec<(u64, Vec<SymId>)>;
type OuterParamAccessList = Vec<(u32, usize, Vec<SymId>)>;

impl TaintBuilder<'_> {
    /// Records synthetic `ParamFnCall` / `OuterParamFnCall` entries for collection
    /// HOF callbacks supplied via formal parameters, struct-parameter fields,
    /// outer-captured parameters, or mixed `if`/`match` branches (`R6-R7-U5`).
    #[expect(
        clippy::too_many_arguments,
        reason = "collection HOF recorder scans parameter callbacks and emits synthetic ParamFnCall edges"
    )]
    pub(super) fn record_collection_hof_param_cbs(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        concrete_cb_indices: &[usize],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (Vec<usize>, u64) {
        let last_idx = args.len().saturating_sub(1);
        let mut param_cb_indices = Vec::new();
        let mut param_cb_infos: Vec<(u64, Vec<SymId>)> = Vec::new();
        let mut outer_cb_infos: Vec<(u32, usize, Vec<SymId>)> = Vec::new();
        let mut cb_pmask = 0u64;
        for (idx, arg) in args.iter().enumerate() {
            if !is_collection_cb_pos(self.interner, mname, arg, idx, last_idx) {
                continue;
            }
            let av = arg_vals.get(idx).copied().unwrap_or(TaintVal::CLEAN);
            let is_concrete = concrete_cb_indices.contains(&idx);
            let (local_accs, outer_accs) = self.resolve_arg_param_accesses(
                call_eid,
                idx,
                arg,
                av,
                is_concrete,
                param_paths,
                expr_vals,
            );
            if !local_accs.is_empty() || !outer_accs.is_empty() {
                param_cb_indices.push(idx);
                for (pmask, path) in local_accs {
                    cb_pmask |= pmask;
                    param_cb_infos.push((pmask, path));
                }
                outer_cb_infos.extend(outer_accs);
            }
        }
        if self.record_flows && (!param_cb_infos.is_empty() || !outer_cb_infos.is_empty()) {
            let extra_val = arg_vals
                .iter()
                .enumerate()
                .filter(|&(i, _)| {
                    !concrete_cb_indices.contains(&i) && !param_cb_indices.contains(&i)
                })
                .fold(TaintVal::CLEAN, |acc, (_, &v)| acc.join(v));
            self.emit_collection_hof_param_calls(
                mname,
                recv_val,
                extra_val,
                param_cb_infos,
                outer_cb_infos,
            );
        }
        (param_cb_indices, cb_pmask)
    }

    fn emit_collection_hof_param_calls(
        &mut self,
        mname: &str,
        recv_val: TaintVal,
        extra_val: TaintVal,
        param_cb_infos: Vec<(u64, Vec<SymId>)>,
        outer_cb_infos: Vec<(u32, usize, Vec<SymId>)>,
    ) {
        let synth = collection_hof_synth_args(mname, recv_val, extra_val);
        for (pmask, path) in param_cb_infos {
            self.record_synthetic_param_fn_call(pmask, path, &synth);
        }
        if let Some(cur_nid) = self.cur_eval_nid
            && !outer_cb_infos.is_empty()
        {
            let outer_synth: Vec<OuterParamFnCallArg> = synth
                .iter()
                .enumerate()
                .map(|(i, a)| OuterParamFnCallArg {
                    label: a.label,
                    param_mask: a.param_mask,
                    outer: match (mname, i) {
                        ("fold" | "foldl" | "scan", 0) | ("foldr", 1) => extra_val.outer,
                        ("foldr", 2) => recv_val.outer.join(extra_val.outer),
                        _ => recv_val.outer,
                    },
                    taint: a.taint,
                })
                .collect();
            for (owner_nid, fn_param, field_path) in outer_cb_infos {
                self.push_outer_param_fn_call(
                    cur_nid as usize,
                    OuterParamFnCall {
                        owner_nid,
                        fn_param,
                        field_path,
                        args: outer_synth.clone(),
                    },
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "resolves direct, mixed-branch, and outer-captured parameter callback references for HOF args"
    )]
    fn resolve_arg_param_accesses(
        &self,
        call_eid: ExprId,
        idx: usize,
        arg: &CallArg,
        av: TaintVal,
        is_concrete: bool,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (LocalParamAccessList, OuterParamAccessList) {
        let mut local_out = Vec::new();
        let mut outer_out = Vec::new();
        if is_concrete && av.param_mask == 0 && av.outer.is_empty() {
            return (local_out, outer_out);
        }
        if let Some(e) = arg.value {
            if let Some(cur_nid) = self.cur_eval_nid {
                let effective_owner = self.param_owner_for_node(cur_nid);
                let flow = self.eval_expr_flow_in(e, Some(effective_owner));
                for r in flow.param_refs {
                    if r.owner_nid == effective_owner {
                        local_out.push((param_bit(r.param_idx), r.src_path));
                    } else {
                        outer_out.push((r.owner_nid, r.param_idx, r.src_path));
                    }
                }
            }
            if local_out.is_empty()
                && outer_out.is_empty()
                && !is_concrete
                && let Some((pmask, path)) =
                    self.extract_param_field_access(e, param_paths, expr_vals)
                && pmask != 0
            {
                local_out.push((pmask, path));
            }
        } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, idx, arg) {
            if let Some(b) = param_paths.get(&d) {
                if b.pmask != 0 {
                    local_out.push((b.pmask, b.prefix.clone()));
                }
            } else if av.param_mask != 0 {
                local_out.push((av.param_mask, Vec::new()));
            }
            for (owner, mask) in av.outer.slots.into_iter().flatten() {
                for p in 0..64 {
                    if (mask >> p) & 1 != 0 {
                        outer_out.push((owner, p, Vec::new()));
                    }
                }
            }
        }
        (local_out, outer_out)
    }
}
