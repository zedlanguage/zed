//! Canonical `DeclId`-keyed struct declaration collection, `O(F)` sibling-field
//! default node interning, call-graph edge wiring, and chained constructor
//! omitted-default closure-env evaluation (`R6-R7-U2`, `R6-R7-U5`, `R6-R9-U4`).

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
use super::closure_env::{ClosureEnvMap, PathClosureEnv, SlotSetId};
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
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
        let def_opt = match self.resolved.decl_def(did) {
            Some(d) => Some(d),
            None => self.resolved.decl_def(raw_did),
        };
        if let Some(def_id) = def_opt {
            self.flows.struct_decl_by_def.insert(def_id, did);
        }
        self.flows
            .struct_decl_by_unique_sym
            .entry(name)
            .and_modify(|slot| *slot = None)
            .or_insert(Some(did));
        let mut field_metas: Vec<ParamTaintInfo> = Vec::new();
        for f in fields {
            if let StructField::Typed {
                name: fname,
                ty,
                default,
                span,
                ..
            } = f
            {
                let fidx = field_metas.len();
                let def_id = self.binder_defs.get(&(*fname, *span)).copied();
                if let Some(d) = def_id {
                    self.struct_field_def_idx.insert((did, d), fidx);
                }
                let declared =
                    extract_ast_type_taint(self.ast, *ty, self.interner, &mut self.lattice);
                let default_nid = default.map(|def_e| {
                    let dnid = self.intern_struct_field_default_node(
                        did, name, *fname, def_e, declared, *span, in_cs,
                    );
                    self.struct_default_owner.insert(dnid, (did, fidx));
                    self.flows
                        .struct_default_exprs
                        .push((did, *fname, def_e, dnid));
                    expr_work.push((def_e, in_cs, Some(dnid)));
                    dnid
                });
                field_metas.push(ParamTaintInfo {
                    name: *fname,
                    def_id,
                    declared_taint: declared,
                    default_expr: *default,
                    default_nid,
                    span: *span,
                });
            }
        }
        self.struct_fields_meta.insert(did, field_metas);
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
    /// expression in `O(1)` without cloning preceding fields (`R6-R9-U4`).
    #[expect(
        clippy::too_many_arguments,
        reason = "struct field default node captures canonical DeclId, declared taint, span, and cryptosafe context"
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
            params: Vec::new(),
            param_name_to_idx: FastHashMap::default(),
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
    /// imported struct fields and chained sibling-field-capturing defaults,
    /// `R6-R9-U4`) at a struct constructor call `S(args...)`.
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
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let Some(struct_decl) = self.resolve_struct_ctor_decl(callee) else {
            if matches!(self.ast.expr(callee), Some(Expr::Atom(_)))
                && (!closure_envs.is_empty() || !self.value_bind_nodes.is_empty())
            {
                self.propagate_atom_ctor_closure_envs(call_eid, args, closure_envs);
            }
            return TaintVal::CLEAN;
        };
        let Some(order) = self.flows.struct_field_order.get(&struct_decl).cloned() else {
            return TaintVal::CLEAN;
        };
        let call_span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
        let mut field_slots =
            self.map_ctor_arg_slots(call_eid, &order, args, arg_vals, closure_envs);
        let mut ctor_env = PathClosureEnv::default();
        for (&fname, slot) in &field_slots {
            if let Some(ce) = slot.carried_env {
                ctor_env.attach_under_path_id(&mut self.env_arena, &[fname], ce);
            }
        }
        let ctor_env_id = self.env_arena.alloc_env(ctor_env);
        closure_envs.merge_expr_env(&mut self.env_arena, call_eid, ctor_env_id);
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
            out.join_in_place(&self.eval_one_struct_omitted_default(
                call_eid,
                call_span,
                fname,
                origin,
                dnid,
                &mut field_slots,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "single omitted struct default checks sibling param demands, HOF calls, and chained closure captures"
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
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let dnid_usize = dnid as usize;
        let mut out = self.eval_struct_default_scalar_val(dnid_usize, summaries, field_slots);
        self.check_struct_default_sink_demands(dnid, field_slots, violations.as_deref_mut());
        let needs_prev_slots = self
            .node_ret_closure_env
            .get(dnid_usize)
            .is_some_and(|e| !e.is_empty())
            || self
                .node_param_fn_calls
                .get(dnid_usize)
                .is_some_and(|v| !v.is_empty())
            || self.flows.struct_default_fns.contains_key(&origin)
            || self.flows.struct_default_field_fns.contains_key(&origin);
        let field_env = if needs_prev_slots {
            let prev_slots = self.build_struct_default_prev_slots(dnid, field_slots, call_span);
            let ret_env = self
                .node_ret_closure_env
                .get(dnid_usize)
                .copied()
                .filter(|e| !e.is_empty())
                .and_then(|e| {
                    let inst = self.env_arena.instantiate(e, prev_slots);
                    (!inst.is_empty()).then_some(inst)
                });
            if prev_slots != SlotSetId::EMPTY {
                out.join_in_place(&self.dispatch_struct_default_calls(
                    dnid_usize,
                    prev_slots,
                    in_cs,
                    summaries,
                    param_paths,
                    call_chains,
                    expr_vals,
                    closure_envs,
                    violations,
                ));
            }
            let combined =
                self.collect_struct_default_closure_env(origin, dnid, prev_slots, ret_env);
            if let Some(fe) = combined {
                closure_envs.attach_expr_field_env(&mut self.env_arena, call_eid, &[fname], fe);
            }
            combined
        } else {
            None
        };
        field_slots.insert(
            fname,
            MappedArgSlot {
                expr: self.nodes[dnid_usize].body,
                pun_def: None,
                src_path: Vec::new(),
                val: out.clone(),
                span: call_span,
                carried_env: field_env,
            },
        );
        out
    }

    fn check_struct_default_sink_demands(
        &mut self,
        dnid: u32,
        field_slots: &FastHashMap<SymId, MappedArgSlot>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let dnid_usize = dnid as usize;
        let sink_mask = self.node_sink_pmask[dnid_usize].clone();
        if sink_mask.is_empty() {
            return;
        }
        let Some(&(decl_id, limit)) = self.struct_default_owner.get(&dnid) else {
            return;
        };
        let Some(metas) = self.struct_fields_meta.get(&decl_id).cloned() else {
            return;
        };
        let mut bits = Vec::new();
        sink_mask.for_each_bit(|p| {
            if p < limit {
                bits.push(p);
            }
        });
        for pidx in bits {
            if let Some(slot) = field_slots.get(&metas[pidx].name) {
                self.check_target_param_slot(
                    dnid_usize,
                    false,
                    pidx,
                    &slot.val,
                    slot.span,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    fn eval_struct_default_scalar_val(
        &self,
        dnid_usize: usize,
        summaries: &[TaintSummary],
        field_slots: &FastHashMap<SymId, MappedArgSlot>,
    ) -> TaintVal {
        let sum = summaries[dnid_usize];
        let ret_mask = &self.node_ret_pmask[dnid_usize];
        let mut val = sum.effective_taint();
        let mut pmask = super::param_mask::ParamMask::EMPTY;
        let mut outer = super::param_mask::OuterCaptures::EMPTY;
        let mut in_sec = TaintSet::CLEAN;
        if !ret_mask.is_empty()
            && let Some(&(decl_id, limit)) = self.struct_default_owner.get(&(dnid_usize as u32))
            && let Some(metas) = self.struct_fields_meta.get(&decl_id)
        {
            ret_mask.for_each_bit(|idx| {
                if idx < limit
                    && let Some(slot) = field_slots.get(&metas[idx].name)
                {
                    val = val.join(slot.val.effective());
                    pmask.union_assign(&slot.val.param_mask);
                    if !slot.val.outer.is_empty() {
                        outer = outer.join(&slot.val.outer);
                    }
                    in_sec = in_sec.join(slot.val.secret);
                }
            });
        }
        let mut tv = TaintVal {
            val,
            domain: sum.domain_taint,
            secret: sum.secret_taint.join(in_sec),
            param_mask: pmask,
            outer,
        };
        self.apply_captured_outer(dnid_usize, &mut tv);
        tv
    }

    fn build_struct_default_prev_slots(
        &mut self,
        dnid: u32,
        field_slots: &FastHashMap<SymId, MappedArgSlot>,
        call_span: Span,
    ) -> SlotSetId {
        let Some(&(decl_id, limit)) = self.struct_default_owner.get(&dnid) else {
            return SlotSetId::EMPTY;
        };
        let Some(metas) = self.struct_fields_meta.get(&decl_id) else {
            return SlotSetId::EMPTY;
        };
        let slots: Vec<MappedArgSlot> = metas
            .iter()
            .take(limit)
            .map(|p| match field_slots.get(&p.name) {
                Some(slot) => slot.clone(),
                None => MappedArgSlot::plain(None, None, TaintVal::CLEAN, call_span),
            })
            .collect();
        self.env_arena.alloc_slots(slots)
    }

    fn map_ctor_arg_slots(
        &self,
        call_eid: ExprId,
        order: &[SymId],
        args: &[CallArg],
        arg_vals: &[TaintVal],
        closure_envs: &ClosureEnvMap,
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
            let tv = arg_vals.get(pos).cloned().unwrap_or(TaintVal::CLEAN);
            let pun_def = resolve_pun_def(self.resolved, call_eid, pos, arg);
            let carried_env = closure_envs.get_expr_or_def(
                arg.value,
                pun_def,
                &self.value_bind_nodes,
                &self.node_ret_closure_env,
            );
            map.insert(
                fname,
                MappedArgSlot {
                    expr: arg.value,
                    pun_def,
                    src_path: Vec::new(),
                    val: tv,
                    span: arg.span,
                    carried_env,
                },
            );
        }
        map
    }
}
