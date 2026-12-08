//! Canonical `DeclId`-keyed struct declaration collection, sibling-field
//! default node interning, call-graph edge wiring, and constructor omitted-default
//! evaluation (`R6-R7-U2`, `R6-R7-U5`).

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, Expr, ExprId, StructField};

use crate::erased::supplied_struct_fields;
use crate::struct_import::UnitStructTable;

use super::TaintSummary;
use super::analyze::{CallableMeta, ParamTaintInfo, TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::hof_carry::param_bit;
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::{MappedArgSlot, resolve_pun_def};
use super::sinks::TaintViolation;
use super::transfer::{TaintVal, extract_ast_type_taint};

impl TaintBuilder<'_> {
    /// Resolves struct constructor callee `callee` to its canonical `DeclId`
    /// (`R6-R7-U2`), using lexical `DefId -> DeclId` resolution first.
    pub(super) fn resolve_struct_ctor_decl(&self, callee: ExprId) -> Option<DeclId> {
        match self.resolved.expr_resolution(callee) {
            Some(Resolution::Single(def_id)) => self.flows.struct_decl_by_def.get(def_id).copied(),
            None => {
                if let Some(Expr::Name(s)) = self.ast.expr(callee) {
                    self.flows
                        .struct_decl_by_unique_sym
                        .get(s)
                        .copied()
                        .flatten()
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "struct decl collection maps canonical DeclId, sibling field defaults, and inherited field origins"
    )]
    pub(super) fn collect_struct_decl(
        &mut self,
        did: DeclId,
        raw_did: DeclId,
        name: SymId,
        fields: &[StructField],
        in_cs: bool,
        struct_table: &UnitStructTable<'_>,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        if let Some(def_id) = self
            .resolved
            .decl_def(did)
            .or_else(|| self.resolved.decl_def(raw_did))
        {
            self.flows.struct_decl_by_def.insert(def_id, did);
        }
        self.flows
            .struct_decl_by_unique_sym
            .entry(name)
            .and_modify(|slot| *slot = None)
            .or_insert(Some(did));
        let mut prev_fields: Vec<ParamTaintInfo> = Vec::new();
        for f in fields {
            if let StructField::Typed {
                name: fname,
                ty,
                default,
                span,
                ..
            } = f
            {
                let def_id = self.binder_defs.get(&(*fname, *span)).copied();
                let declared =
                    extract_ast_type_taint(self.ast, *ty, self.interner, &mut self.lattice);
                let default_nid = default.map(|def_e| {
                    let prev_clone: Vec<ParamTaintInfo> = prev_fields
                        .iter()
                        .map(|pp| ParamTaintInfo {
                            default_expr: None,
                            default_nid: None,
                            ..*pp
                        })
                        .collect();
                    let dnid = self.intern_struct_field_default_node(
                        did, name, *fname, def_e, declared, *span, in_cs, prev_clone,
                    );
                    self.flows
                        .struct_default_exprs
                        .push((did, *fname, def_e, dnid));
                    expr_work.push((def_e, in_cs, Some(dnid)));
                    dnid
                });
                prev_fields.push(ParamTaintInfo {
                    name: *fname,
                    def_id,
                    declared_taint: declared,
                    default_expr: *default,
                    default_nid,
                    span: *span,
                });
            }
        }
        let flat = struct_table.expand_fields(did);
        let mut order = Vec::with_capacity(flat.len());
        for ff in flat {
            order.push(ff.name);
            self.flows
                .struct_field_origin
                .insert((did, ff.name), (ff.owner_decl, ff.name));
        }
        self.flows.struct_field_order.insert(did, order);
    }

    /// Interns a synthetic callable node for a direct struct field default
    /// expression keyed by canonical `DeclId` (`R6-R7-U2`) and seeded with
    /// preceding sibling fields (`R6-R7-U5`).
    #[expect(
        clippy::too_many_arguments,
        reason = "struct field default node captures canonical DeclId, sibling fields, declared taint, span, and cryptosafe context"
    )]
    pub(super) fn intern_struct_field_default_node(
        &mut self,
        struct_decl: DeclId,
        struct_sym: SymId,
        field_sym: SymId,
        def_expr: ExprId,
        declared_taint: Option<TaintSet>,
        field_span: Span,
        in_cs: bool,
        preceding_fields: Vec<ParamTaintInfo>,
    ) -> u32 {
        let sname = self.interner.resolve(struct_sym).unwrap_or("struct");
        let fname = self.interner.resolve(field_sym).unwrap_or("field");
        let name = format!("{sname}.{fname}");
        let span = self.ast.expr_span(def_expr).unwrap_or(field_span);
        let nid = self.intern_node(CallableMeta {
            key: TaintNodeKey::StructFieldDefault(struct_decl, field_sym),
            name,
            span,
            body: Some(def_expr),
            extra_exprs: Vec::new(),
            params: preceding_fields,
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
            .insert((struct_decl, field_sym), nid);
        nid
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
        let Some(struct_decl) = self.resolve_struct_ctor_decl(callee) else {
            return;
        };
        let Some(order) = self.flows.struct_field_order.get(&struct_decl) else {
            return;
        };
        let supplied = supplied_struct_fields(order, args);
        for &fname in order {
            if !supplied.contains(&fname)
                && let Some(&origin) = self.flows.struct_field_origin.get(&(struct_decl, fname))
                && let Some(&dnid) = self.flows.struct_default_nodes.get(&origin)
            {
                gb.add_edge(caller, DsNodeId(dnid));
            }
        }
    }

    /// Joins taint summaries of all omitted struct field defaults (including
    /// imported struct fields and sibling-field-capturing defaults, `R6-R7-U5`)
    /// at a struct constructor call `S(args...)`.
    #[expect(
        clippy::too_many_arguments,
        reason = "struct ctor omitted-default evaluation maps sibling fields, records closure envs, and checks demands"
    )]
    pub(super) fn eval_struct_ctor_omitted_defaults(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let Some(struct_decl) = self.resolve_struct_ctor_decl(callee) else {
            return TaintVal::CLEAN;
        };
        let Some(order) = self.flows.struct_field_order.get(&struct_decl).cloned() else {
            return TaintVal::CLEAN;
        };
        let call_span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
        let mut field_slots = self.map_ctor_arg_slots(call_eid, &order, args, arg_vals);
        let supplied = supplied_struct_fields(&order, args);
        let mut out = TaintVal::CLEAN;
        for &fname in &order {
            if supplied.contains(&fname) {
                continue;
            }
            let Some(&origin) = self.flows.struct_field_origin.get(&(struct_decl, fname)) else {
                continue;
            };
            let Some(&dnid) = self.flows.struct_default_nodes.get(&origin) else {
                continue;
            };
            out = out.join(self.eval_one_struct_omitted_default(
                call_eid,
                call_span,
                fname,
                origin,
                dnid,
                &mut field_slots,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "single omitted struct default checks sibling param demands, HOF calls, and closure captures"
    )]
    fn eval_one_struct_omitted_default(
        &mut self,
        call_eid: ExprId,
        call_span: Span,
        fname: SymId,
        origin: (DeclId, SymId),
        dnid: u32,
        field_slots: &mut FastHashMap<SymId, MappedArgSlot>,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let dnid_usize = dnid as usize;
        let prev_slots: Vec<MappedArgSlot> = self.nodes[dnid_usize]
            .params
            .iter()
            .map(|p| {
                field_slots.get(&p.name).cloned().unwrap_or(MappedArgSlot {
                    expr: None,
                    pun_def: None,
                    src_path: Vec::new(),
                    val: TaintVal::CLEAN,
                    span: call_span,
                })
            })
            .collect();
        let prev_vals: Vec<TaintVal> = prev_slots.iter().map(|s| s.val).collect();
        let mut out = self.eval_omitted_param_default(dnid_usize, summaries, &prev_vals);
        field_slots.insert(
            fname,
            MappedArgSlot {
                expr: self.nodes[dnid_usize].body,
                pun_def: None,
                src_path: Vec::new(),
                val: out,
                span: call_span,
            },
        );
        let sum = summaries[dnid_usize];
        for (pidx, slot) in prev_slots.iter().enumerate() {
            if sum.param_sink_mask & param_bit(pidx) != 0 {
                self.check_target_param_slot(
                    dnid_usize,
                    &sum,
                    false,
                    pidx,
                    slot.val,
                    slot.span,
                    violations.as_deref_mut(),
                );
            }
        }
        if !prev_slots.is_empty() {
            let dcalls = self.node_param_fn_calls[dnid_usize].clone();
            for call in dcalls {
                out = out.join(self.dispatch_param_fn_call(
                    &call,
                    &prev_slots,
                    true,
                    in_cs,
                    summaries,
                    param_paths,
                    expr_vals,
                    closure_envs,
                    violations.as_deref_mut(),
                ));
            }
            if self.struct_default_has_capturing_closure(origin, dnid) {
                closure_envs.push_expr_binding(call_eid, dnid, prev_slots);
            }
        }
        out
    }

    fn map_ctor_arg_slots(
        &self,
        call_eid: ExprId,
        order: &[SymId],
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) -> FastHashMap<SymId, MappedArgSlot> {
        let mut map = FastHashMap::default();
        let mut next_pos = 0usize;
        for (pos, arg) in args.iter().enumerate() {
            let fname = if let Some(lbl) = arg.label {
                lbl
            } else {
                while next_pos < order.len()
                    && args.iter().any(|a| a.label == Some(order[next_pos]))
                {
                    next_pos += 1;
                }
                let Some(&f) = order.get(next_pos) else {
                    continue;
                };
                next_pos += 1;
                f
            };
            let tv = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
            map.insert(
                fname,
                MappedArgSlot {
                    expr: arg.value,
                    pun_def: resolve_pun_def(self.resolved, call_eid, pos, arg),
                    src_path: Vec::new(),
                    val: tv,
                    span: arg.span,
                },
            );
        }
        map
    }

    fn struct_default_has_capturing_closure(&self, origin: (DeclId, SymId), dnid: u32) -> bool {
        let captures = |lnid: u32| {
            let idx = lnid as usize;
            self.node_outer_param_fn_calls
                .get(idx)
                .is_some_and(|v| v.iter().any(|c| c.owner_nid == dnid))
                || self
                    .node_captured_pmask
                    .get(idx)
                    .is_some_and(|c| c.slots.iter().flatten().any(|&(o, _)| o == dnid))
        };
        if self
            .flows
            .struct_default_fns
            .get(&origin)
            .is_some_and(|v| v.iter().any(|&f| captures(f)))
        {
            return true;
        }
        self.flows
            .struct_default_field_fns
            .get(&origin)
            .is_some_and(|m| m.iter().any(|(_, v)| v.iter().any(|&f| captures(f))))
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method sink precheck resolves optional method sink rule and checks arguments"
    )]
    pub(super) fn check_method_sink_if_needed(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        targets: &[u32],
        receiver: ExprId,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let call_span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
        if !self.is_user_run_method(mname, call_eid)
            && let Some(sink) = self.config.find_sink(mname, true).cloned()
        {
            let decl_nid = self.find_method_sink_decl_nid(call_eid, targets, mname);
            self.check_method_sink_call(
                &sink, decl_nid, receiver, recv_val, args, arg_vals, call_span, summaries,
                expr_vals, violations,
            );
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "non-sanitizer callee finisher validates param bounds and joins mapped, captured, and callback outputs"
    )]
    pub(super) fn finish_non_sanitizer_callee(
        &mut self,
        nid: usize,
        sum: &TaintSummary,
        callee_expr: Option<ExprId>,
        callee_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        call_span: Span,
        all_in_secret: TaintSet,
        summaries: &[TaintSummary],
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
        cb_ret: TaintVal,
        outer_ret: TaintVal,
    ) -> TaintVal {
        if let Some(vs) = violations {
            self.check_callee_param_bounds(
                nid,
                args,
                arg_vals,
                param_offset,
                recv_span,
                call_span,
                summaries,
                vs,
            );
        }
        let (mut call_val, mapped_taints) = self.apply_single_callee_mapped(
            nid,
            sum,
            args,
            arg_vals,
            param_offset,
            all_in_secret,
            summaries,
        );
        self.apply_captured_and_lambda_flows(nid, &mut call_val, &mapped_taints);
        self.apply_closure_env_captures(nid, callee_expr, callee_val, closure_envs, &mut call_val);
        call_val.join(cb_ret).join(outer_ret)
    }
}
