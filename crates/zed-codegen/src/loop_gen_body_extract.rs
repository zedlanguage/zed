//! Fail-closed extractor lowering a validated ZIR scalar loop-body [`RegionId`]
//! into a flat content-addressed [`LoopBodyProgram`] or [`ThetaScalarBody`]
//! (`0` `unsafe`), strictly gated on `i64` overflow-elision and exact `Int`/`Bool`
//! operand type proofs.

use zed_ds::Id;
use zed_zir::{
    ConstVal, ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule,
};

use crate::abi_map::ValRepr;
use crate::loop_gen::LoopGenError;
pub(crate) use crate::loop_gen::try_extract_theta_scalar_body;
use crate::loop_gen_body::BodyInst;
use crate::loop_gen_body_ssa::{BodyValType, map_bin_op, map_un_op};
use crate::loop_gen_exec::{check_scalar_bin_op, check_scalar_un_op, fits_i64_bounds};
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::ModuleOptPlan;

pub(crate) const fn bad_body(reason: &'static str) -> LoopGenError {
    LoopGenError::InvalidSpec { reason }
}

pub(crate) fn edge_i64_bounds(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    module
        .edge_fact(vid)?
        .domain
        .as_ref()
        .and_then(domain_i128_bounds)
        .filter(|&(lo, hi)| fits_i64_bounds(lo, hi))
}

enum YieldTarget {
    Root,
    FailOut(ValueId),
    SelectThen(Box<SelectThenData>),
    SelectElse {
        out_vid: ValueId,
        cond: u32,
        prev_in_select: bool,
        then_val: u32,
    },
}

struct SelectThenData {
    out_vid: ValueId,
    cond: u32,
    br_false: RegionId,
    forwarded: Vec<u32>,
    prev_in_select: bool,
}

struct RegionFrame<'a> {
    nodes: &'a [NodeId],
    result: Option<ValueId>,
    cursor: usize,
    allow_fail: bool,
    yield_to: YieldTarget,
}

pub(crate) struct BodyExtractor<'a> {
    module: &'a ZirModule,
    opt: &'a ModuleOptPlan,
    rc: &'a ModuleRcPlan,
    allows_fail: bool,
    capture_outer: bool,
    next_param_idx: u32,
    pub(crate) captures: Vec<ValueId>,
    pub(crate) insts: Vec<BodyInst>,
    pub(crate) slot_types: Vec<BodyValType>,
    slot_bounds: Vec<Option<(i128, i128)>>,
    pub(crate) val_slots: Vec<Option<u32>>,
    pub(crate) has_guard_fail: bool,
    in_select_branch: bool,
}

impl<'a> BodyExtractor<'a> {
    pub(crate) fn new(
        module: &'a ZirModule,
        opt: &'a ModuleOptPlan,
        rc: &'a ModuleRcPlan,
        allows_fail: bool,
        capture_outer: bool,
        param_count: usize,
        node_count: usize,
    ) -> Self {
        let cap = param_count.saturating_add(node_count);
        Self {
            module,
            opt,
            rc,
            allows_fail,
            capture_outer,
            next_param_idx: param_count as u32,
            captures: Vec::new(),
            insts: Vec::with_capacity(cap),
            slot_types: Vec::with_capacity(cap),
            slot_bounds: Vec::with_capacity(cap),
            val_slots: vec![None; module.values.len()],
            has_guard_fail: false,
            in_select_branch: false,
        }
    }

    pub(crate) fn push(
        &mut self,
        inst: BodyInst,
        ty: BodyValType,
        bounds: Option<(i128, i128)>,
    ) -> u32 {
        let idx = self.insts.len() as u32;
        self.insts.push(inst);
        self.slot_types.push(ty);
        self.slot_bounds.push(bounds);
        idx
    }

    fn set_slot(&mut self, vid: ValueId, slot: u32) {
        if let Some(dst) = self.val_slots.get_mut(vid.index()) {
            *dst = Some(slot);
        }
    }

    pub(crate) fn slot_of(&mut self, vid: ValueId) -> Result<u32, LoopGenError> {
        if let Some(s) = self.val_slots.get(vid.index()).copied().flatten() {
            return Ok(s);
        }
        if !self.capture_outer {
            return Err(bad_body(
                "ZIR loop body references unbound value outside region",
            ));
        }
        if let Some(ValueOrigin::NodeOutput { node, index: 0 }) =
            self.module.values.get(vid).map(|v| v.origin)
            && let Some(NodeKind::Const(cid)) = self.module.nodes.get(node).map(|n| n.kind)
        {
            let slot = self.lower_const(cid)?;
            self.set_slot(vid, slot);
            return Ok(slot);
        }
        let (ty, bounds) = match self.opt.repr(vid) {
            ValRepr::UnboxedI64 => (
                BodyValType::Int,
                Some(edge_i64_bounds(self.module, vid).ok_or(bad_body(
                    "captured Theta Int lacks proved signed i64 bounds",
                ))?),
            ),
            ValRepr::UnboxedBool => (BodyValType::Bool, None),
            _ => return Err(bad_body("Theta capture is not an unboxed Int/Bool scalar")),
        };
        let p = self.next_param_idx;
        self.next_param_idx += 1;
        let slot = self.push(BodyInst::Param(p), ty, bounds);
        self.captures.push(vid);
        self.set_slot(vid, slot);
        Ok(slot)
    }

    fn make_region_frame(
        &self,
        rid: RegionId,
        allow_fail: bool,
        yield_to: YieldTarget,
        require_single: bool,
    ) -> Result<RegionFrame<'a>, LoopGenError> {
        let reg = self
            .module
            .regions
            .get(rid)
            .ok_or(bad_body("ZIR loop body region id out of bounds"))?;
        if require_single && reg.results.len() != 1 {
            return Err(bad_body(
                "ZIR loop body region must yield exactly 1 scalar result",
            ));
        }
        let rplan = self.rc.region(rid);
        if self.capture_outer
            && let Some(rp) = rplan
            && (!rp.entry_ops.is_empty() || !rp.exit_ops.is_empty())
        {
            return Err(bad_body(
                "Theta scalar body carries non-empty Perceus RC ops",
            ));
        }
        let nodes = rplan.map_or(reg.nodes.as_slice(), |rp| rp.node_order.as_slice());
        Ok(RegionFrame {
            nodes,
            result: reg.results.first().copied(),
            cursor: 0,
            allow_fail,
            yield_to,
        })
    }

    pub(crate) fn lower_region_nodes(
        &mut self,
        rid: RegionId,
        allow_fail: bool,
    ) -> Result<(), LoopGenError> {
        let mut regions =
            vec![self.make_region_frame(rid, allow_fail, YieldTarget::Root, false)?];
        while let Some(mut frame) = regions.pop() {
            if frame.cursor < frame.nodes.len() {
                let (nid, af) = (frame.nodes[frame.cursor], frame.allow_fail);
                frame.cursor += 1;
                regions.push(frame);
                if self.capture_outer
                    && self
                        .rc
                        .node(nid)
                        .is_some_and(|n| !n.pre.is_empty() || !n.post.is_empty())
                {
                    return Err(bad_body("Theta scalar body node carries Perceus RC ops"));
                }
                if self.capture_outer && self.opt.node(nid).is_dead {
                    continue;
                }
                self.lower_node(nid, af, &mut regions)?;
            } else {
                self.finish_region(frame, &mut regions)?;
            }
        }
        Ok(())
    }

    fn finish_region(
        &mut self,
        frame: RegionFrame<'a>,
        regions: &mut Vec<RegionFrame<'a>>,
    ) -> Result<(), LoopGenError> {
        match frame.yield_to {
            YieldTarget::Root => Ok(()),
            YieldTarget::FailOut(out_vid) => {
                let slot = self.slot_of(frame.result.unwrap_or(ValueId(0)))?;
                self.set_slot(out_vid, slot);
                Ok(())
            }
            YieldTarget::SelectThen(sel) => {
                let slot = self.slot_of(frame.result.unwrap_or(ValueId(0)))?;
                self.bind_region_params(sel.br_false, &sel.forwarded);
                let next = YieldTarget::SelectElse {
                    out_vid: sel.out_vid,
                    cond: sel.cond,
                    prev_in_select: sel.prev_in_select,
                    then_val: slot,
                };
                regions.push(self.make_region_frame(sel.br_false, false, next, true)?);
                Ok(())
            }
            YieldTarget::SelectElse {
                out_vid,
                cond,
                prev_in_select,
                then_val,
            } => {
                let ev = self.slot_of(frame.result.unwrap_or(ValueId(0)))?;
                self.in_select_branch = prev_in_select;
                let ty = self.slot_types[then_val as usize];
                if ty != self.slot_types[ev as usize] {
                    return Err(bad_body("Gamma Select branch type mismatch"));
                }
                let nb = (ty == BodyValType::Int)
                    .then(|| {
                        self.slot_bounds[then_val as usize]
                            .zip(self.slot_bounds[ev as usize])
                            .map(|((a, b), (c, d))| (a.min(c), b.max(d)))
                    })
                    .flatten();
                let inst = BodyInst::Select {
                    cond,
                    then_val,
                    else_val: ev,
                };
                let s = self.push(inst, ty, nb);
                self.set_slot(out_vid, s);
                Ok(())
            }
        }
    }

    pub(crate) fn lower_single_region(
        &mut self,
        rid: RegionId,
        allow_fail: bool,
    ) -> Result<u32, LoopGenError> {
        let frame = self.make_region_frame(rid, allow_fail, YieldTarget::Root, true)?;
        let res_vid = frame.result.unwrap_or(ValueId(0));
        self.lower_region_nodes(rid, allow_fail)?;
        self.slot_of(res_vid)
    }

    fn lower_node(
        &mut self,
        nid: NodeId,
        allow_fail: bool,
        regions: &mut Vec<RegionFrame<'a>>,
    ) -> Result<(), LoopGenError> {
        let node = self
            .module
            .nodes
            .get(nid)
            .ok_or(bad_body("ZIR loop body node id out of bounds"))?;
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
        let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
        if outputs.len() != 1 {
            return Err(bad_body("ZIR loop body node must produce exactly 1 output"));
        }
        let mut in_slots = Vec::with_capacity(inputs.len());
        for &vid in inputs {
            in_slots.push(self.slot_of(vid)?);
        }
        match node.kind {
            NodeKind::Const(cid) => {
                let s = self.lower_const(cid)?;
                self.set_slot(outputs[0], s);
            }
            NodeKind::Prim(op) => {
                let s = self.lower_prim(nid, op, &in_slots, allow_fail)?;
                self.set_slot(outputs[0], s);
            }
            NodeKind::Gamma { branches } => {
                self.push_gamma(branches, &in_slots, outputs[0], allow_fail, regions)?;
            }
            _ => return Err(bad_body("unsupported ZIR node kind in scalar loop body")),
        }
        Ok(())
    }

    fn lower_const(&mut self, cid: zed_zir::ConstId) -> Result<u32, LoopGenError> {
        match self.module.const_val(cid) {
            Some(ConstVal::Int(n)) => {
                let v = n
                    .to_i64()
                    .ok_or(bad_body("ZIR loop body integer constant overflows i64"))?;
                let v128 = i128::from(v);
                Ok(self.push(BodyInst::ConstInt(v), BodyValType::Int, Some((v128, v128))))
            }
            Some(ConstVal::Bool(b)) => {
                Ok(self.push(BodyInst::ConstBool(*b), BodyValType::Bool, None))
            }
            _ => Err(bad_body("unsupported constant kind in scalar loop body")),
        }
    }

    fn lower_prim(
        &mut self,
        nid: NodeId,
        op: PrimOp,
        in_slots: &[u32],
        allow_fail: bool,
    ) -> Result<u32, LoopGenError> {
        let nopt = if self.in_select_branch {
            crate::proof_opts::NodeOptInfo::default()
        } else {
            self.opt.node(nid)
        };
        if let Some(uop) = map_un_op(op) {
            let [a] = *in_slots else {
                return Err(bad_body("unary prim requires 1 input"));
            };
            let (ty, nb) = check_scalar_un_op(
                uop,
                self.slot_types[a as usize],
                self.slot_bounds[a as usize],
                nopt.elide_overflow,
            )?;
            return Ok(self.push(BodyInst::Un(uop, a), ty, nb));
        }
        let Some(bop) = map_bin_op(op) else {
            return Err(bad_body("unsupported prim op in scalar loop body"));
        };
        let [a, b] = *in_slots else {
            return Err(bad_body("binary prim requires 2 inputs"));
        };
        let (ty, nb, guard_fail) = check_scalar_bin_op(
            &self.insts,
            bop,
            b,
            self.slot_types[a as usize],
            self.slot_types[b as usize],
            self.slot_bounds[a as usize],
            self.slot_bounds[b as usize],
            nopt,
            allow_fail && self.allows_fail,
        )?;
        self.has_guard_fail |= guard_fail;
        Ok(self.push(BodyInst::Bin(bop, a, b), ty, nb))
    }

    fn push_gamma(
        &mut self,
        branches: zed_zir::IdSpan,
        in_slots: &[u32],
        out_vid: ValueId,
        allow_fail: bool,
        regions: &mut Vec<RegionFrame<'a>>,
    ) -> Result<(), LoopGenError> {
        let brs = self.module.gamma_branches(branches).unwrap_or(&[]);
        if brs.len() != 2 || in_slots.is_empty() {
            return Err(bad_body(
                "ZIR loop body Gamma requires 2 branches and a predicate",
            ));
        }
        let cond = in_slots[0];
        if self.slot_types[cond as usize] != BodyValType::Bool {
            return Err(bad_body("ZIR loop body Gamma predicate must be Bool"));
        }
        let forwarded = &in_slots[1..];
        let (br_false, br_true) = (brs[0], brs[1]);
        if let Some((fail_on_true, atom_id, live_br)) =
            detect_fail_arm(self.module, br_false, br_true)
        {
            if !allow_fail || !self.allows_fail {
                return Err(bad_body("fail-atom Gamma not allowed in non-fallible body"));
            }
            self.has_guard_fail = true;
            self.push(
                BodyInst::GuardFail {
                    cond,
                    fail_on_true,
                    atom_id,
                },
                BodyValType::Bool,
                None,
            );
            self.bind_region_params(live_br, forwarded);
            regions.push(self.make_region_frame(
                live_br,
                allow_fail,
                YieldTarget::FailOut(out_vid),
                true,
            )?);
            return Ok(());
        }
        let prev_in_select = self.in_select_branch;
        self.in_select_branch = true;
        let sel = Box::new(SelectThenData {
            out_vid,
            cond,
            br_false,
            forwarded: forwarded.to_vec(),
            prev_in_select,
        });
        self.bind_region_params(br_true, forwarded);
        regions.push(self.make_region_frame(br_true, false, YieldTarget::SelectThen(sel), true)?);
        Ok(())
    }

    fn bind_region_params(&mut self, rid: RegionId, forwarded: &[u32]) {
        if let Some(reg) = self.module.regions.get(rid) {
            for (&p, &slot) in reg.params.iter().zip(forwarded.iter()) {
                self.set_slot(p, slot);
            }
        }
    }
}

fn detect_fail_arm(
    module: &ZirModule,
    br_f: RegionId,
    br_t: RegionId,
) -> Option<(bool, u32, RegionId)> {
    branch_pure_const_atom(module, br_t)
        .map(|a| (true, a, br_f))
        .or_else(|| branch_pure_const_atom(module, br_f).map(|a| (false, a, br_t)))
}

fn branch_pure_const_atom(module: &ZirModule, rid: RegionId) -> Option<u32> {
    let reg = module.regions.get(rid)?;
    if reg.results.len() != 1 || reg.nodes.len() != 1 {
        return None;
    }
    let nid = reg.nodes[0];
    if module.node_outputs(nid) != Some(&[reg.results[0]]) {
        return None;
    }
    let NodeKind::Const(cid) = module.nodes.get(nid)?.kind else {
        return None;
    };
    match module.const_val(cid)? {
        ConstVal::Atom(sym) => Some(sym.0),
        _ => None,
    }
}
