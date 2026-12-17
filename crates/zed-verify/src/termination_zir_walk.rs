//! Strictly iterative RVSDG ZIR fact extractor for ZIR-bound termination
//! verification (`design/05-02 §4.1–§4.4`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::linear::LinearIneq;
use crate::termination_zir_arith::{
    I64Bound, eval_exact_i64_arith, is_exact_arith_op, is_non_alloc_scalar_arith,
    param_edge_fact_i64_bound, prim_allocates_heap,
};
use crate::termination_zir_bounds::extract_edge_fact_interval;
use crate::termination_zir_ineq::{
    AffineArena, FlatArg, ValModel, affine_ge, affine_le, eval_prim_model,
    extract_single_var_target, sub_affine,
};
use crate::termination_zir_theta::{ZirThetaInfo, extract_theta_info};

pub(crate) struct ZirCallSite {
    pub(crate) callee: u32,
    pub(crate) is_tail_call: bool,
    pub(crate) explicit_guards: Vec<LinearIneq>,
    pub(crate) raw_neq_guards: Vec<(u32, Int)>,
    pub(crate) guards: Vec<LinearIneq>,
    pub(crate) args: Vec<Option<FlatArg>>,
}

pub(crate) enum ReturnVal {
    IntraCall(u32),
    Expr {
        arg: FlatArg,
        explicit_guards: Vec<LinearIneq>,
        raw_neq_guards: Vec<(u32, Int)>,
    },
    Unknown,
}

pub(crate) struct ZirExtCallSite {
    pub(crate) callee: FuncId,
    pub(crate) explicit_guards: Vec<LinearIneq>,
    pub(crate) raw_neq_guards: Vec<(u32, Int)>,
    pub(crate) args: Vec<Option<FlatArg>>,
}

pub(crate) struct ZirMemberFacts {
    pub(crate) intra_calls: Vec<ZirCallSite>,
    pub(crate) ext_callees: FastHashSet<FuncId>,
    pub(crate) ext_calls: Vec<ZirExtCallSite>,
    pub(crate) has_indirect_call: bool,
    pub(crate) has_heap_alloc: bool,
    pub(crate) has_bigint_arith_alloc: bool,
    pub(crate) i64_arith_param_deps: FastHashSet<u32>,
    pub(crate) has_combinator_op: bool,
    pub(crate) has_open_range: bool,
    pub(crate) thetas: Vec<ZirThetaInfo>,
    pub(crate) param_cand_lo: FastHashMap<u32, Int>,
    pub(crate) param_cand_hi: FastHashMap<u32, Int>,
    pub(crate) ret_cand_lo: Option<Int>,
    pub(crate) return_vals: Vec<ReturnVal>,
}

type BranchGuards = (
    Option<LinearIneq>,
    Option<LinearIneq>,
    Option<(u32, Int)>,
    Option<(u32, Int)>,
);

struct RegionFrame {
    region: RegionId,
    in_tail: bool,
    guards: Vec<LinearIneq>,
    neq_guards: Vec<(u32, Int)>,
}

struct ZirWalkState<'a> {
    module: &'a ZirModule,
    func_to_member: &'a FastHashMap<FuncId, u32>,
    arena: AffineArena,
    models: FastHashMap<ValueId, ValModel>,
    int_bounds: FastHashMap<ValueId, I64Bound>,
    gamma_outputs: FastHashSet<ValueId>,
    facts: ZirMemberFacts,
    work: Vec<RegionFrame>,
}

pub(crate) fn extract_member_facts(
    module: &ZirModule,
    body: RegionId,
    func_to_member: &FastHashMap<FuncId, u32>,
) -> ZirMemberFacts {
    let mut state = ZirWalkState {
        module,
        func_to_member,
        arena: AffineArena::default(),
        models: FastHashMap::default(),
        int_bounds: FastHashMap::default(),
        gamma_outputs: FastHashSet::default(),
        facts: ZirMemberFacts {
            intra_calls: Vec::new(),
            ext_callees: FastHashSet::default(),
            ext_calls: Vec::new(),
            has_indirect_call: false,
            has_heap_alloc: false,
            has_bigint_arith_alloc: false,
            i64_arith_param_deps: FastHashSet::default(),
            has_combinator_op: false,
            has_open_range: false,
            thetas: Vec::new(),
            param_cand_lo: FastHashMap::default(),
            param_cand_hi: FastHashMap::default(),
            ret_cand_lo: None,
            return_vals: Vec::new(),
        },
        work: Vec::new(),
    };
    if let Some(root) = module.regions.get(body) {
        for (idx, &vid) in root.params.iter().enumerate() {
            let p = idx as u32;
            if !is_non_int_numeric(module, vid) {
                state.models.insert(vid, ValModel::Param(p));
            }
            let (lo, hi) = extract_edge_fact_interval(module, vid);
            if let Some(l) = lo {
                state.facts.param_cand_lo.insert(p, l);
            }
            if let Some(h) = hi {
                state.facts.param_cand_hi.insert(p, h);
            }
            if let Some(ib) = param_edge_fact_i64_bound(module, vid, p) {
                state.int_bounds.insert(vid, ib);
            }
        }
        if let Some(&res_vid) = root.results.first() {
            state.facts.ret_cand_lo = extract_edge_fact_interval(module, res_vid).0;
        }
    }
    state.work.push(RegionFrame {
        region: body,
        in_tail: true,
        guards: Vec::new(),
        neq_guards: Vec::new(),
    });
    while let Some(frame) = state.work.pop() {
        if let Some(reg) = module.regions.get(frame.region) {
            let tail_val = (frame.in_tail && reg.results.len() == 1).then(|| reg.results[0]);
            for &nid in &reg.nodes {
                state.visit_node(nid, tail_val, &frame.guards, &frame.neq_guards);
            }
            if let Some(tv) = tail_val
                && !state.gamma_outputs.contains(&tv)
            {
                state.record_tail_return(tv, &frame.guards, &frame.neq_guards);
            }
        }
    }
    state.facts
}

impl ZirWalkState<'_> {
    fn visit_node(
        &mut self,
        nid: NodeId,
        tail_val: Option<ValueId>,
        guards: &[LinearIneq],
        neq_guards: &[(u32, Int)],
    ) {
        let Some(node) = self.module.nodes.get(nid) else {
            return;
        };
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
        let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let Some(param_vid) = self
                    .module
                    .regions
                    .get(node.region)
                    .and_then(|r| r.params.get(index as usize))
                    .copied()
                    && let Some(&out) = outputs.first()
                {
                    if let Some(&m) = self.models.get(&param_vid) {
                        self.models.insert(out, m);
                    }
                    if let Some(ib) = self.int_bounds.get(&param_vid).cloned() {
                        self.int_bounds.insert(out, ib);
                    }
                }
            }
            NodeKind::Const(cid) => self.visit_const(cid, outputs),
            NodeKind::Prim(op) => self.record_prim(op, inputs, outputs),
            NodeKind::Lambda { body, .. } => {
                self.facts.has_heap_alloc = true;
                self.push_region(body, false, guards, neq_guards);
            }
            NodeKind::Apply { target } => {
                self.record_apply(target, inputs, outputs, tail_val, guards, neq_guards);
            }
            NodeKind::Gamma { branches } => {
                for &out in outputs {
                    self.gamma_outputs.insert(out);
                }
                self.schedule_gamma(branches, inputs, outputs, tail_val, guards, neq_guards);
            }
            NodeKind::Theta { body } => {
                self.facts
                    .thetas
                    .push(extract_theta_info(self.module, body));
                self.push_region(body, false, guards, neq_guards);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.push_region(body, false, guards, neq_guards);
                for arm in self.module.else_arms(arms).unwrap_or(&[]) {
                    self.push_region(arm.handler, false, guards, neq_guards);
                }
                if let Some(def_r) = default_arm {
                    self.push_region(def_r, false, guards, neq_guards);
                }
            }
            NodeKind::ParBool { branches, .. }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                for &br in self.module.gamma_branches(branches).unwrap_or(&[]) {
                    self.push_region(br, false, guards, neq_guards);
                }
            }
            NodeKind::PortCall { .. } | NodeKind::Return => {}
        }
    }

    fn record_tail_return(
        &mut self,
        tv: ValueId,
        guards: &[LinearIneq],
        neq_guards: &[(u32, Int)],
    ) {
        match self.models.get(&tv).copied() {
            Some(ValModel::CallResult(callee)) => {
                self.facts.return_vals.push(ReturnVal::IntraCall(callee));
            }
            Some(m) => {
                self.facts.return_vals.push(ReturnVal::Expr {
                    arg: self.arena.materialize_arg(m),
                    explicit_guards: guards.to_vec(),
                    raw_neq_guards: neq_guards.to_vec(),
                });
            }
            None => self.facts.return_vals.push(ReturnVal::Unknown),
        }
    }

    fn visit_const(&mut self, cid: zed_zir::ConstId, outputs: &[ValueId]) {
        let Some(cv) = self.module.const_val(cid) else {
            return;
        };
        match cv {
            ConstVal::Int(n) => {
                if let Some(small) = n.as_small() {
                    if let Some(&out) = outputs.first() {
                        self.int_bounds.insert(
                            out,
                            I64Bound {
                                lo: small,
                                hi: small,
                                param_deps: Vec::new(),
                            },
                        );
                    }
                } else {
                    self.facts.has_heap_alloc = true;
                }
                if let Some(&out) = outputs.first() {
                    let id = self.arena.push_const(n.clone());
                    self.models.insert(out, ValModel::Affine(id));
                }
            }
            ConstVal::Str(_) | ConstVal::Bytes(_) | ConstVal::Rat(_) => {
                self.facts.has_heap_alloc = true;
            }
            _ => {}
        }
    }

    fn push_region(
        &mut self,
        region: RegionId,
        in_tail: bool,
        guards: &[LinearIneq],
        neq_guards: &[(u32, Int)],
    ) {
        self.work.push(RegionFrame {
            region,
            in_tail,
            guards: guards.to_vec(),
            neq_guards: neq_guards.to_vec(),
        });
    }

    fn record_prim(&mut self, op: PrimOp, inputs: &[ValueId], outputs: &[ValueId]) {
        if prim_allocates_heap(op, inputs.len()) {
            self.facts.has_heap_alloc = true;
        }
        if is_exact_arith_op(op) && !is_non_alloc_scalar_arith(self.module, op, inputs) {
            if let Some(ib) = eval_exact_i64_arith(op, inputs, &self.int_bounds) {
                for &p in &ib.param_deps {
                    self.facts.i64_arith_param_deps.insert(p);
                }
                if let Some(&out) = outputs.first() {
                    self.int_bounds.insert(out, ib);
                }
            } else {
                self.facts.has_bigint_arith_alloc = true;
            }
        }
        if matches!(
            op,
            PrimOp::Reindex
                | PrimOp::Group
                | PrimOp::Discard
                | PrimOp::Classes
                | PrimOp::PrefixScan
                | PrimOp::Join3
                | PrimOp::JoinNWay
                | PrimOp::CollPartWin
                | PrimOp::CollPatch
        ) {
            self.facts.has_combinator_op = true;
        }
        if matches!(op, PrimOp::RangeMakeOpen) {
            self.facts.has_open_range = true;
        }
        if let Some(&out) = outputs.first()
            && !is_non_int_numeric(self.module, out)
            && !inputs.iter().any(|&v| is_non_int_numeric(self.module, v))
            && let Some(m) = eval_prim_model(op, inputs, &self.models, &mut self.arena)
        {
            self.models.insert(out, m);
        }
    }

    fn record_apply(
        &mut self,
        target: ApplyTarget,
        inputs: &[ValueId],
        outputs: &[ValueId],
        tail_val: Option<ValueId>,
        guards: &[LinearIneq],
        neq_guards: &[(u32, Int)],
    ) {
        match target {
            ApplyTarget::Indirect => self.facts.has_indirect_call = true,
            ApplyTarget::Direct(callee_fid) => {
                if let Some(&callee) = self.func_to_member.get(&callee_fid) {
                    let is_tail_call = tail_val.is_some_and(|tv| outputs.first() == Some(&tv));
                    let args = inputs
                        .iter()
                        .map(|v| self.models.get(v).map(|&m| self.arena.materialize_arg(m)))
                        .collect();
                    if let Some(&out) = outputs.first() {
                        self.models.insert(out, ValModel::CallResult(callee));
                    }
                    self.facts.intra_calls.push(ZirCallSite {
                        callee,
                        is_tail_call,
                        explicit_guards: guards.to_vec(),
                        raw_neq_guards: neq_guards.to_vec(),
                        guards: Vec::new(),
                        args,
                    });
                } else {
                    let args = inputs
                        .iter()
                        .map(|v| self.models.get(v).map(|&m| self.arena.materialize_arg(m)))
                        .collect();
                    self.facts.ext_callees.insert(callee_fid);
                    self.facts.ext_calls.push(ZirExtCallSite {
                        callee: callee_fid,
                        explicit_guards: guards.to_vec(),
                        raw_neq_guards: neq_guards.to_vec(),
                        args,
                    });
                }
            }
        }
    }

    fn schedule_gamma(
        &mut self,
        branches: IdSpan,
        inputs: &[ValueId],
        outputs: &[ValueId],
        tail_val: Option<ValueId>,
        guards: &[LinearIneq],
        neq_guards: &[(u32, Int)],
    ) {
        let brs = self.module.gamma_branches(branches).unwrap_or(&[]);
        let br_tail = tail_val.is_some_and(|tv| outputs.first() == Some(&tv));
        let (true_g, false_g, true_neq, false_neq) = if brs.len() == 2 {
            inputs.first().map_or((None, None, None, None), |&sel| {
                self.extract_branch_guards(sel)
            })
        } else {
            (None, None, None, None)
        };
        for (idx, &br) in brs.iter().enumerate() {
            if let Some(br_reg) = self.module.regions.get(br) {
                for (p_idx, &p_vid) in br_reg.params.iter().enumerate() {
                    if let Some(fwd) = inputs.get(1 + p_idx) {
                        if let Some(&m) = self.models.get(fwd) {
                            self.models.insert(p_vid, m);
                        }
                        if let Some(ib) = self.int_bounds.get(fwd).cloned() {
                            self.int_bounds.insert(p_vid, ib);
                        }
                    }
                }
            }
            let mut g = guards.to_vec();
            let mut ng = neq_guards.to_vec();
            if idx == 0 {
                if let Some(fg) = &false_g {
                    g.push(fg.clone());
                }
                if let Some(fnq) = &false_neq {
                    ng.push(fnq.clone());
                }
            } else if idx == 1 {
                if let Some(tg) = &true_g {
                    g.push(tg.clone());
                }
                if let Some(tnq) = &true_neq {
                    ng.push(tnq.clone());
                }
            }
            self.work.push(RegionFrame {
                region: br,
                in_tail: br_tail,
                guards: g,
                neq_guards: ng,
            });
        }
    }

    fn extract_branch_guards(&self, sel: ValueId) -> BranchGuards {
        let Some(ValueOrigin::NodeOutput { node, .. }) =
            self.module.values.get(sel).map(|v| v.origin)
        else {
            return (None, None, None, None);
        };
        let Some(NodeKind::Prim(op)) = self.module.nodes.get(node).map(|n| n.kind) else {
            return (None, None, None, None);
        };
        let ins = self.module.node_inputs(node).unwrap_or(&[]);
        if ins.len() != 2 || ins.iter().any(|&v| is_non_int_numeric(self.module, v)) {
            return (None, None, None, None);
        }
        let (Some((lm, lc)), Some((rm, rc))) = (
            self.models
                .get(&ins[0])
                .and_then(|&m| self.arena.materialize(m)),
            self.models
                .get(&ins[1])
                .and_then(|&m| self.arena.materialize(m)),
        ) else {
            return (None, None, None, None);
        };
        let (dm, dc) = sub_affine(lm, lc, rm, rc);
        let (one, neg) = (Int::one(), dc.neg());
        let le = |c| Some(affine_le(&dm, c));
        let ge = |c| Some(affine_ge(&dm, c));
        match op {
            PrimOp::Lt => (le(neg.sub(&one)), ge(neg), None, None),
            PrimOp::Le => (le(neg.clone()), ge(neg.add(&one)), None, None),
            PrimOp::Gt => (ge(neg.add(&one)), le(neg), None, None),
            PrimOp::Ge => (ge(neg.clone()), le(neg.sub(&one)), None, None),
            PrimOp::Eq => (None, None, None, extract_single_var_target(&dm, &dc)),
            PrimOp::Ne => (None, None, extract_single_var_target(&dm, &dc), None),
            _ => (None, None, None, None),
        }
    }
}

pub(crate) fn is_non_int_numeric(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| matches!(f.ty, ZirType::F64 | ZirType::F32 | ZirType::Rat))
}
