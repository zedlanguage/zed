//! Strictly iterative RVSDG ZIR fact extractor for
//! [`super::verify_termination_cert_against_zir`].

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeId, NodeKind, PrimOp, RegionId, ValueId,
    ValueOrigin, ZirModule,
};

use super::ineq::{
    ValModel, affine_ge, affine_le, collect_edge_fact_bounds, eval_prim_model, sub_affine,
    to_affine,
};
use crate::linear::{LinearIneq, LinearTerm};

pub(super) struct ZirCallSite {
    pub(super) callee: u32,
    pub(super) is_tail_call: bool,
    pub(super) guards: Vec<LinearIneq>,
    pub(super) args: Vec<Option<ValModel>>,
}

pub(super) struct ZirMemberFacts {
    pub(super) intra_calls: Vec<ZirCallSite>,
    pub(super) ext_callees: FastHashSet<FuncId>,
    pub(super) has_indirect_call: bool,
    pub(super) has_heap_alloc: bool,
    pub(super) has_combinator_op: bool,
    pub(super) has_open_range: bool,
    pub(super) theta_count: usize,
}

struct RegionFrame {
    region: RegionId,
    in_tail: bool,
    guards: Vec<LinearIneq>,
}

struct ZirWalkState<'a> {
    module: &'a ZirModule,
    param_count: u32,
    func_to_member: &'a FastHashMap<FuncId, u32>,
    param_lbs: FastHashMap<u32, Int>,
    models: FastHashMap<ValueId, ValModel>,
    facts: ZirMemberFacts,
    work: Vec<RegionFrame>,
}

pub(super) fn extract_member_facts(
    module: &ZirModule,
    body: RegionId,
    func_to_member: &FastHashMap<FuncId, u32>,
    param_count: u32,
) -> ZirMemberFacts {
    let mut state = ZirWalkState {
        module,
        param_count,
        func_to_member,
        param_lbs: FastHashMap::default(),
        models: FastHashMap::default(),
        facts: ZirMemberFacts {
            intra_calls: Vec::new(),
            ext_callees: FastHashSet::default(),
            has_indirect_call: false,
            has_heap_alloc: false,
            has_combinator_op: false,
            has_open_range: false,
            theta_count: 0,
        },
        work: Vec::new(),
    };
    let mut param_bounds = Vec::new();
    if let Some(root) = module.regions.get(body) {
        for (idx, &vid) in root.params.iter().enumerate() {
            let p = idx as u32;
            state.models.insert(vid, ValModel::Param(p));
            collect_edge_fact_bounds(module, vid, p, &mut param_bounds, &mut state.param_lbs);
        }
    }
    state.work.push(RegionFrame {
        region: body,
        in_tail: true,
        guards: param_bounds,
    });
    while let Some(frame) = state.work.pop() {
        if let Some(reg) = module.regions.get(frame.region) {
            let tail_val = (frame.in_tail && reg.results.len() == 1).then(|| reg.results[0]);
            for &nid in &reg.nodes {
                state.visit_node(nid, tail_val, &frame.guards);
            }
        }
    }
    state.facts
}

impl ZirWalkState<'_> {
    fn visit_node(&mut self, nid: NodeId, tail_val: Option<ValueId>, guards: &[LinearIneq]) {
        let Some(node) = self.module.nodes.get(nid) else {
            return;
        };
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
        let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::LoadParam { index } if index < self.param_count => {
                if let Some(&out) = outputs.first() {
                    self.models.insert(out, ValModel::Param(index));
                }
            }
            NodeKind::Const(cid) => self.visit_const(cid, outputs),
            NodeKind::Prim(op) => self.record_prim(op, inputs, outputs),
            NodeKind::Lambda { body, .. } => {
                self.facts.has_heap_alloc = true;
                self.push_region(body, false, guards);
            }
            NodeKind::Apply { target } => {
                self.record_apply(target, inputs, outputs, tail_val, guards);
            }
            NodeKind::Gamma { branches } => {
                self.schedule_gamma(branches, inputs, outputs, tail_val, guards);
            }
            NodeKind::Theta { body } => {
                self.facts.theta_count += 1;
                self.push_region(body, false, guards);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                self.push_region(body, false, guards);
                for arm in self.module.else_arms(arms).unwrap_or(&[]) {
                    self.push_region(arm.handler, false, guards);
                }
                if let Some(def_r) = default_arm {
                    self.push_region(def_r, false, guards);
                }
            }
            NodeKind::PortCall { .. } | NodeKind::Return | NodeKind::LoadParam { .. } => {}
        }
    }

    fn visit_const(&mut self, cid: zed_zir::ConstId, outputs: &[ValueId]) {
        let Some(cv) = self.module.const_val(cid) else {
            return;
        };
        match cv {
            ConstVal::Int(n) => {
                if let Some(&out) = outputs.first() {
                    self.models
                        .insert(out, ValModel::Affine(FastHashMap::default(), n.clone()));
                }
            }
            ConstVal::Str(_) | ConstVal::Bytes(_) => self.facts.has_heap_alloc = true,
            _ => {}
        }
    }

    fn push_region(&mut self, region: RegionId, in_tail: bool, guards: &[LinearIneq]) {
        self.work.push(RegionFrame {
            region,
            in_tail,
            guards: guards.to_vec(),
        });
    }

    fn record_prim(&mut self, op: PrimOp, inputs: &[ValueId], outputs: &[ValueId]) {
        if prim_allocates_heap(op, inputs.len()) {
            self.facts.has_heap_alloc = true;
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
        ) {
            self.facts.has_combinator_op = true;
        }
        if matches!(op, PrimOp::RangeMakeOpen) {
            self.facts.has_open_range = true;
        }
        if let Some(&out) = outputs.first()
            && let Some(m) = eval_prim_model(op, inputs, &self.models)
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
    ) {
        match target {
            ApplyTarget::Indirect => self.facts.has_indirect_call = true,
            ApplyTarget::Direct(callee_fid) => {
                if let Some(&callee) = self.func_to_member.get(&callee_fid) {
                    let is_tail_call = tail_val.is_some_and(|tv| outputs.first() == Some(&tv));
                    let args = inputs.iter().map(|v| self.models.get(v).cloned()).collect();
                    self.facts.intra_calls.push(ZirCallSite {
                        callee,
                        is_tail_call,
                        guards: guards.to_vec(),
                        args,
                    });
                } else {
                    self.facts.ext_callees.insert(callee_fid);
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
    ) {
        let brs = self.module.gamma_branches(branches).unwrap_or(&[]);
        let br_tail = tail_val.is_some_and(|tv| outputs.first() == Some(&tv));
        let (true_g, false_g) = inputs
            .first()
            .map_or((None, None), |&sel| self.extract_branch_guards(sel));
        for (idx, &br) in brs.iter().enumerate() {
            if let Some(br_reg) = self.module.regions.get(br) {
                for (p_idx, &p_vid) in br_reg.params.iter().enumerate() {
                    if let Some(fwd) = inputs.get(1 + p_idx)
                        && let Some(m) = self.models.get(fwd).cloned()
                    {
                        self.models.insert(p_vid, m);
                    }
                }
            }
            let mut g = guards.to_vec();
            // RVSDG Gamma dispatches `brs[usize::from(pred)]`: 0 = false/else, 1 = true/then.
            if idx == 0
                && let Some(fg) = &false_g
            {
                g.push(fg.clone());
            } else if idx == 1
                && let Some(tg) = &true_g
            {
                g.push(tg.clone());
            }
            self.work.push(RegionFrame {
                region: br,
                in_tail: br_tail,
                guards: g,
            });
        }
    }

    fn extract_branch_guards(&self, sel: ValueId) -> (Option<LinearIneq>, Option<LinearIneq>) {
        let Some(ValueOrigin::NodeOutput { node, .. }) =
            self.module.values.get(sel).map(|v| v.origin)
        else {
            return (None, None);
        };
        let Some(NodeKind::Prim(op)) = self.module.nodes.get(node).map(|n| n.kind) else {
            return (None, None);
        };
        let ins = self.module.node_inputs(node).unwrap_or(&[]);
        if ins.len() != 2 {
            return (None, None);
        }
        let (Some((lm, lc)), Some((rm, rc))) = (
            self.models.get(&ins[0]).and_then(to_affine),
            self.models.get(&ins[1]).and_then(to_affine),
        ) else {
            return (None, None);
        };
        let diff = sub_affine(lm, lc, rm, rc);
        match op {
            PrimOp::Lt => (
                Some(affine_le(&diff.0, diff.1.neg().sub(&Int::one()))),
                Some(affine_ge(&diff.0, diff.1.neg())),
            ),
            PrimOp::Le => (
                Some(affine_le(&diff.0, diff.1.neg())),
                Some(affine_ge(&diff.0, diff.1.neg().add(&Int::one()))),
            ),
            PrimOp::Gt => (
                Some(affine_ge(&diff.0, diff.1.neg().add(&Int::one()))),
                Some(affine_le(&diff.0, diff.1.neg())),
            ),
            PrimOp::Ge => (
                Some(affine_ge(&diff.0, diff.1.neg())),
                Some(affine_le(&diff.0, diff.1.neg().sub(&Int::one()))),
            ),
            PrimOp::Eq => self.extract_eq_guard(true, &diff.0, &diff.1),
            PrimOp::Ne => self.extract_eq_guard(false, &diff.0, &diff.1),
            _ => (None, None),
        }
    }

    fn extract_eq_guard(
        &self,
        is_eq: bool,
        map: &FastHashMap<u32, Int>,
        c: &Int,
    ) -> (Option<LinearIneq>, Option<LinearIneq>) {
        if map.len() != 1 {
            return (None, None);
        }
        let Some((&var, coeff)) = map.iter().next() else {
            return (None, None);
        };
        let target = if coeff == &Int::one() {
            c.neg()
        } else if coeff == &Int::from(-1) {
            c.clone()
        } else {
            return (None, None);
        };
        let neq_ge = self
            .param_lbs
            .get(&var)
            .filter(|lb| **lb == target)
            .map(|lb| LinearIneq {
                terms: vec![LinearTerm {
                    var,
                    coeff: Int::from(-1),
                }],
                bound: lb.add(&Int::one()).neg(),
            });
        if is_eq {
            (None, neq_ge)
        } else {
            (neq_ge, None)
        }
    }
}

fn prim_allocates_heap(op: PrimOp, arity: usize) -> bool {
    match op {
        PrimOp::TupleMake => arity > 0,
        PrimOp::ArrayMake
        | PrimOp::ArrayPush
        | PrimOp::ArrayPop
        | PrimOp::ArraySet
        | PrimOp::ArraySlice
        | PrimOp::ArrayConcat
        | PrimOp::RecordMake
        | PrimOp::RecordWith(_)
        | PrimOp::AtomWrap(_)
        | PrimOp::MapMake
        | PrimOp::MapSet
        | PrimOp::MapRemove
        | PrimOp::MapKeys
        | PrimOp::MapValues
        | PrimOp::MapInverse
        | PrimOp::MapImage
        | PrimOp::SetMake
        | PrimOp::SetInsert
        | PrimOp::SetRemove
        | PrimOp::SetUnion
        | PrimOp::SetInter
        | PrimOp::SetDiff
        | PrimOp::BytesMake
        | PrimOp::BytesSlice
        | PrimOp::BytesConcat
        | PrimOp::RangeMake { .. }
        | PrimOp::RangeMakeOpen
        | PrimOp::RangeSlice
        | PrimOp::Reindex
        | PrimOp::Group
        | PrimOp::Discard
        | PrimOp::Classes
        | PrimOp::SeqMake
        | PrimOp::SeqConcat
        | PrimOp::SeqSlice
        | PrimOp::SeqSliceByKey
        | PrimOp::SeqSort
        | PrimOp::SeqChunkBy
        | PrimOp::SeqOrderedValues
        | PrimOp::PrefixScan
        | PrimOp::Join3
        | PrimOp::JoinDiff
        | PrimOp::JoinNWay => true,
        _ => false,
    }
}
