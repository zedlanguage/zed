//! Parameter-default and struct-field-default taint node interning, call-graph
//! wiring for omitted defaults, and constructor omitted-default propagation
//! (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId, Param, RecordField};

use crate::erased::supplied_struct_fields;

use super::TaintSummary;
use super::analyze::{CallableMeta, ParamTaintInfo, TaintBuilder, TaintNodeKey};
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_demand::map_call_arg_param_indices;
use super::sinks::{TaintViolation, make_param_violation};
use super::transfer::{TaintVal, extract_ast_type_taint, extract_secret_subset};

impl TaintBuilder<'_> {
    pub(super) fn build_param_infos(
        &mut self,
        params: &[Param],
        is_method: bool,
        owner_name: &str,
        in_cs: bool,
    ) -> Vec<ParamTaintInfo> {
        let mut out = Vec::with_capacity(params.len() + usize::from(is_method));
        if is_method {
            out.push(ParamTaintInfo {
                name: SymId(u32::MAX),
                def_id: None,
                declared_taint: None,
                default_expr: None,
                default_nid: None,
                span: Span::synthetic(),
            });
        }
        for p in params {
            let def_id = self.binder_defs.get(&(p.name, p.span)).copied();
            let declared = p.ty.and_then(|tid| {
                extract_ast_type_taint(self.ast, tid, self.interner, &mut self.lattice)
            });
            if let (Some(d), Some(t)) = (def_id, declared) {
                let sec = extract_secret_subset(t, &self.lattice);
                self.def_var_taint.insert(d, TaintVal::from_set(t, sec));
            }
            let default_nid = p.default.map(|def_e| {
                let prev_params: Vec<ParamTaintInfo> = out
                    .iter()
                    .map(|pp| ParamTaintInfo {
                        default_expr: None,
                        default_nid: None,
                        ..*pp
                    })
                    .collect();
                self.intern_param_default_node(
                    def_e,
                    owner_name,
                    p.name,
                    declared,
                    p.span,
                    in_cs,
                    prev_params,
                )
            });
            out.push(ParamTaintInfo {
                name: p.name,
                def_id,
                declared_taint: declared,
                default_expr: p.default,
                default_nid,
                span: p.span,
            });
        }
        out
    }

    pub(super) fn eval_record_taint(
        &mut self,
        eid: ExprId,
        fs: &[RecordField],
        locals: &FastHashMap<DefId, TaintVal>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let mut acc = TaintVal::CLEAN;
        for (idx, f) in fs.iter().enumerate() {
            let fv = if let Some(v) = f.value {
                self.live_val(v, expr_vals)
            } else {
                let res = self.resolved.record_field_pun_resolution(eid, idx).copied();
                self.lookup_resolution_taint(res.as_ref(), locals)
            };
            acc = acc.join(fv);
        }
        acc
    }

    pub(super) fn eval_control_taint(
        &self,
        expr: &Expr,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let get = |id: ExprId| self.live_val(id, expr_vals);
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let out = get(*cond).join(get(*then_branch));
                else_branch.map_or(out, |eb| out.join(get(eb)))
            }
            Expr::Match { scrutinee, arms } => arms.iter().fold(get(*scrutinee), |acc, arm| {
                let g = arm.guard.map_or(TaintVal::CLEAN, get);
                acc.join(g).join(get(arm.body))
            }),
            Expr::Else { expr: base, arms } => arms
                .iter()
                .fold(get(*base), |acc, arm| acc.join(get(arm.body))),
            Expr::For { gens, guard, body } => {
                let mut dom = gens
                    .iter()
                    .fold(TaintSet::CLEAN, |acc, g| acc.join(get(g.iter).domain));
                if let Some(g) = guard {
                    dom = dom.join(get(*g).effective());
                }
                let mut res = get(*body);
                res.domain = res.domain.join(dom);
                res
            }
            Expr::Block { stmts, tail } => {
                let mut out = tail.map_or(TaintVal::CLEAN, get);
                for &sid in stmts {
                    out = out.join(self.stmt_block_taint(sid, tail.is_none(), expr_vals));
                }
                out
            }
            _ => TaintVal::CLEAN,
        }
    }

    /// Interns a synthetic callable node for a parameter default expression so
    /// direct sink/param violations inside the default are checked and callers
    /// omitting the parameter inherit its computed [`TaintSummary`].
    #[expect(
        clippy::too_many_arguments,
        reason = "param default node captures sibling preceding params, declared taint, span, and cryptosafe context"
    )]
    pub(super) fn intern_param_default_node(
        &mut self,
        def_expr: ExprId,
        owner_name: &str,
        param_name: SymId,
        declared_taint: Option<TaintSet>,
        param_span: Span,
        in_cs: bool,
        preceding_params: Vec<ParamTaintInfo>,
    ) -> u32 {
        let pname = self.interner.resolve(param_name).unwrap_or("param");
        let name = format!("{owner_name}::{pname}");
        let span = self.ast.expr_span(def_expr).unwrap_or(param_span);
        self.intern_node(CallableMeta {
            key: TaintNodeKey::ParamDefault(def_expr),
            name,
            span,
            body: Some(def_expr),
            extra_exprs: Vec::new(),
            params: preceding_params,
            is_value_bind: false,
            is_sanitizer: false,
            in_cryptosafe: in_cs,
            is_foreign_source: false,
            declared_annot_taint: None,
            declared_ret_taint: declared_taint,
            ret_span: param_span,
        })
    }

    /// Interns a synthetic callable node for a direct struct field default expression.
    pub(super) fn intern_struct_field_default_node(
        &mut self,
        struct_sym: SymId,
        field_sym: SymId,
        def_expr: ExprId,
        declared_taint: Option<TaintSet>,
        field_span: Span,
        in_cs: bool,
    ) -> u32 {
        let sname = self.interner.resolve(struct_sym).unwrap_or("struct");
        let fname = self.interner.resolve(field_sym).unwrap_or("field");
        let name = format!("{sname}.{fname}");
        let span = self.ast.expr_span(def_expr).unwrap_or(field_span);
        let nid = self.intern_node(CallableMeta {
            key: TaintNodeKey::StructFieldDefault(struct_sym, field_sym),
            name,
            span,
            body: Some(def_expr),
            extra_exprs: Vec::new(),
            params: Vec::new(),
            is_value_bind: false,
            is_sanitizer: false,
            in_cryptosafe: in_cs,
            is_foreign_source: false,
            declared_annot_taint: None,
            declared_ret_taint: declared_taint,
            ret_span: field_span,
        });
        self.flows
            .struct_default_nodes
            .insert((struct_sym, field_sym), nid);
        nid
    }

    /// Wires call-graph edges from `caller` to synthetic parameter-default nodes
    /// for any parameter of `callee_nid` omitted by `args`.
    pub(super) fn wire_omitted_param_default_edges(
        &self,
        callee_nid: usize,
        args: &[CallArg],
        param_offset: usize,
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
    ) {
        let meta = &self.nodes[callee_nid];
        if meta.params.iter().all(|p| p.default_nid.is_none()) {
            return;
        }
        let param_indices = map_call_arg_param_indices(meta, args, param_offset);
        for (pidx, p) in meta.params.iter().enumerate() {
            if pidx < param_offset {
                continue;
            }
            if let Some(dnid) = p.default_nid
                && !param_indices.contains(&pidx)
            {
                gb.add_edge(caller, DsNodeId(dnid));
            }
        }
    }

    /// Wires call-graph edges from `caller` to omitted struct field default
    /// nodes (including fields inherited through `StructField::Import`).
    pub(super) fn wire_omitted_struct_default_edges(
        &self,
        callee: ExprId,
        args: &[CallArg],
        caller: DsNodeId,
        gb: &mut DiGraphBuilder,
    ) {
        let Some(Expr::Name(s)) = self.ast.expr(callee) else {
            return;
        };
        let Some(order) = self.flows.struct_field_order.get(s) else {
            return;
        };
        let supplied = supplied_struct_fields(order, args);
        for &fname in order {
            if !supplied.contains(&fname)
                && let Some(&origin) = self.flows.struct_field_origin.get(&(*s, fname))
                && let Some(&dnid) = self.flows.struct_default_nodes.get(&origin)
            {
                gb.add_edge(caller, DsNodeId(dnid));
            }
        }
    }

    /// Joins taint summaries of all omitted struct field defaults (including
    /// imported struct fields) at a struct constructor call `S(args...)`.
    pub(super) fn eval_struct_ctor_omitted_defaults(
        &self,
        callee: ExprId,
        args: &[CallArg],
        summaries: &[TaintSummary],
    ) -> TaintVal {
        let Some(Expr::Name(s)) = self.ast.expr(callee) else {
            return TaintVal::CLEAN;
        };
        let Some(order) = self.flows.struct_field_order.get(s) else {
            return TaintVal::CLEAN;
        };
        let supplied = supplied_struct_fields(order, args);
        let mut out = TaintVal::CLEAN;
        for &fname in order {
            if !supplied.contains(&fname)
                && let Some(&origin) = self.flows.struct_field_origin.get(&(*s, fname))
                && let Some(&dnid) = self.flows.struct_default_nodes.get(&origin)
            {
                out = out.join(self.default_node_val(dnid as usize, summaries));
            }
        }
        out
    }

    /// Converts a synthetic default node's summary (and any captured enclosing
    /// parameter mask) into a [`TaintVal`] in the current caller's context.
    pub(super) fn default_node_val(&self, dnid: usize, summaries: &[TaintSummary]) -> TaintVal {
        let sum = summaries[dnid];
        let mut tv = TaintVal {
            val: sum.value_taint,
            domain: sum.domain_taint,
            secret: sum.secret_taint,
            param_mask: 0,
            outer: OuterCaptures::EMPTY,
        };
        self.apply_captured_outer(dnid, &mut tv);
        tv
    }

    /// Reports a declared taint-bound violation on a `ParamDefault` or
    /// `StructFieldDefault` synthetic node using [`make_param_violation`].
    pub(super) fn check_default_declared_bound(
        &self,
        nid: usize,
        body_val: TaintVal,
        violations: &mut Vec<TaintViolation>,
    ) {
        let meta = &self.nodes[nid];
        let Some(max_t) = meta.declared_ret_taint else {
            return;
        };
        let actual = body_val.effective();
        if !self.lattice.le(actual, max_t) {
            violations.push(make_param_violation(
                &meta.name,
                0,
                actual,
                max_t,
                meta.span,
                meta.ret_span,
                &self.lattice,
            ));
        }
    }

    /// Maps receiver, explicit arguments, and omitted parameter defaults onto
    /// `nid`'s parameter slots and applies `sum` to compute output [`TaintVal`].
    #[expect(
        clippy::too_many_arguments,
        reason = "maps receiver, explicit args, and omitted defaults onto callee summary slots"
    )]
    pub(super) fn apply_single_callee_mapped(
        &self,
        nid: usize,
        sum: &TaintSummary,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        mut all_in_secret: TaintSet,
        summaries: &[TaintSummary],
    ) -> (TaintVal, Vec<TaintSet>) {
        let meta = &self.nodes[nid];
        let param_indices = map_call_arg_param_indices(meta, args, param_offset);
        let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
        let slot_count = meta.params.len().max(arg_vals.len()).max(max_idx);
        let mut supplied = vec![false; slot_count];
        let mut slot_vals = vec![TaintVal::CLEAN; slot_count];
        let mut mapped_outer: Vec<(usize, TaintVal)> = Vec::new();
        for idx in 0..param_offset.min(arg_vals.len()) {
            supplied[idx] = true;
            slot_vals[idx] = slot_vals[idx].join(arg_vals[idx]);
            mapped_outer.push((idx, arg_vals[idx]));
        }
        for (pos, &pidx) in param_indices.iter().enumerate() {
            if let Some(&av) = arg_vals.get(pos + param_offset)
                && pidx < slot_count
            {
                supplied[pidx] = true;
                slot_vals[pidx] = slot_vals[pidx].join(av);
                mapped_outer.push((pidx, av));
            }
        }
        for (pidx, p) in meta.params.iter().enumerate() {
            if pidx < slot_count
                && !supplied[pidx]
                && let Some(dnid) = p.default_nid
            {
                let dtv =
                    self.eval_omitted_param_default(dnid as usize, summaries, &slot_vals[..pidx]);
                slot_vals[pidx] = slot_vals[pidx].join(dtv);
                all_in_secret = all_in_secret.join(dtv.secret);
                mapped_outer.push((pidx, dtv));
            }
        }
        let mapped_taints: Vec<TaintSet> = slot_vals.iter().map(|v| v.effective()).collect();
        let res_t = sum.apply_to_args(&mapped_taints);
        let mut res_pmask = 0u64;
        for (idx, sv) in slot_vals.iter().enumerate() {
            if sum.param_flows_to_return(idx) {
                res_pmask |= sv.param_mask;
            }
        }
        let res_sec = sum.secret_taint.join(if sum.param_to_return_mask != 0 {
            all_in_secret
        } else {
            TaintSet::CLEAN
        });
        let res_outer = collect_mapped_outer_pmask(sum, &mapped_outer);
        (
            TaintVal {
                val: res_t,
                domain: sum.domain_taint,
                secret: res_sec,
                param_mask: res_pmask,
                outer: res_outer,
            },
            mapped_taints,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "unresolved call fallback records param calls, HOF sinks, and omitted struct defaults"
    )]
    pub(super) fn eval_unresolved_call_taint(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        joined_args: TaintVal,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let callee_val = self.live_val(callee, expr_vals);
        if let Some((pmask, fpath)) =
            self.extract_param_field_access(callee, param_paths, expr_vals)
        {
            self.record_param_fn_call(pmask, fpath, args, arg_vals);
        } else if let Some(cur_nid) = self.cur_eval_nid
            && let Some(r) = self
                .eval_expr_flow_in(callee, Some(cur_nid))
                .param_refs
                .into_iter()
                .find(|r| r.owner_nid == cur_nid)
        {
            self.record_param_fn_call(param_bit(r.param_idx), r.src_path, args, arg_vals);
        } else {
            self.record_param_fn_call(callee_val.param_mask, Vec::new(), args, arg_vals);
        }
        self.check_unresolved_hof_sink_args(
            call_eid, None, args, arg_vals, summaries, expr_vals, violations,
        );
        let omitted_defaults = self.eval_struct_ctor_omitted_defaults(callee, args, summaries);
        callee_val.join(joined_args).join(omitted_defaults)
    }

    pub(super) fn apply_sanitizer_callee(
        &mut self,
        nid: usize,
        sum: &TaintSummary,
        all_in_taint: TaintSet,
        all_in_secret: TaintSet,
        in_cs: bool,
        record_use: bool,
    ) -> TaintVal {
        if record_use {
            self.record_user_sanitizer_use(nid, all_in_taint);
        }
        let out_t = sum.declared_return_taint.unwrap_or(TaintSet::CLEAN);
        let sec = if in_cs && self.config.strict_cryptosafe_secrets {
            all_in_secret.join(sum.secret_taint)
        } else {
            extract_secret_subset(out_t, &self.lattice)
        };
        TaintVal::from_set(out_t, sec)
    }
}

fn collect_mapped_outer_pmask(sum: &TaintSummary, mapped: &[(usize, TaintVal)]) -> OuterCaptures {
    let mut out = OuterCaptures::EMPTY;
    for &(pidx, av) in mapped {
        if sum.param_flows_to_return(pidx) {
            out = out.join(av.outer);
        }
    }
    out
}
