//! Fail-closed extractor lowering a validated ZIR scalar loop-body [`RegionId`]
//! into a flat content-addressed [`LoopBodyProgram`] (`0` `unsafe`).

use zed_ds::Id;
use zed_intern::Interner;
use zed_zir::{
    ConstVal, FrameWindowPlan, NodeId, NodeKind, PatchPlan, PrimOp, RegionId, SplicePlan,
    ThetaLoopPlan, ValueId, ZirModule, alpha_hash_module, validate_module,
};

use crate::CodegenError;
use crate::loop_gen::{LoopDependenceSpec, LoopGenError, LoopGenPlan, classify_loop_exec_plan};
use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyKind, LoopBodyProgram, ZirLoopBodyRef,
    compute_loop_body_digest, compute_loop_gen_digest_with_body, is_safe_const_divisor,
};

fn bad_body(reason: &'static str) -> LoopGenError {
    LoopGenError::InvalidSpec { reason }
}

struct BodyExtractor<'a> {
    module: &'a ZirModule,
    kind: LoopBodyKind,
    insts: Vec<BodyInst>,
    val_slots: Vec<Option<u32>>,
    has_guard_fail: bool,
}

impl BodyExtractor<'_> {
    fn push(&mut self, inst: BodyInst) -> u32 {
        let idx = self.insts.len() as u32;
        self.insts.push(inst);
        idx
    }

    fn slot_of(&self, vid: ValueId) -> Result<u32, LoopGenError> {
        self.val_slots
            .get(vid.index())
            .copied()
            .flatten()
            .ok_or(LoopGenError::InvalidSpec {
                reason: "ZIR loop body references unbound value outside region",
            })
    }

    fn lower_region(&mut self, rid: RegionId, allow_fail: bool) -> Result<u32, LoopGenError> {
        let Some(reg) = self.module.regions.get(rid) else {
            return Err(bad_body("ZIR loop body region id out of bounds"));
        };
        if reg.results.len() != 1 {
            return Err(bad_body(
                "ZIR loop body region must yield exactly 1 scalar result",
            ));
        }
        for &nid in &reg.nodes {
            self.lower_node(nid, allow_fail)?;
        }
        self.slot_of(reg.results[0])
    }

    fn lower_node(&mut self, nid: NodeId, allow_fail: bool) -> Result<(), LoopGenError> {
        let Some(node) = self.module.nodes.get(nid) else {
            return Err(bad_body("ZIR loop body node id out of bounds"));
        };
        let inputs = self.module.node_inputs(nid).unwrap_or(&[]);
        let outputs = self.module.node_outputs(nid).unwrap_or(&[]);
        if outputs.len() != 1 {
            return Err(bad_body("ZIR loop body node must produce exactly 1 output"));
        }
        let mut in_slots = Vec::with_capacity(inputs.len());
        for &vid in inputs {
            in_slots.push(self.slot_of(vid)?);
        }
        let slot = match node.kind {
            NodeKind::Const(cid) => self.lower_const(cid)?,
            NodeKind::Prim(op) => self.lower_prim(op, &in_slots, allow_fail)?,
            NodeKind::Gamma { branches } => self.lower_gamma(branches, &in_slots, allow_fail)?,
            _ => return Err(bad_body("unsupported ZIR node kind in scalar loop body")),
        };
        self.val_slots[outputs[0].index()] = Some(slot);
        Ok(())
    }

    fn lower_const(&mut self, cid: zed_zir::ConstId) -> Result<u32, LoopGenError> {
        match self.module.const_val(cid) {
            Some(ConstVal::Int(n)) => {
                let Some(v) = n.to_i64() else {
                    return Err(bad_body("ZIR loop body integer constant overflows i64"));
                };
                Ok(self.push(BodyInst::ConstInt(v)))
            }
            Some(ConstVal::Bool(b)) => Ok(self.push(BodyInst::ConstBool(*b))),
            _ => Err(bad_body("unsupported constant kind in scalar loop body")),
        }
    }

    fn lower_prim(
        &mut self,
        op: PrimOp,
        in_slots: &[u32],
        allow_fail: bool,
    ) -> Result<u32, LoopGenError> {
        if let Some(uop) = map_un_op(op) {
            let [a] = *in_slots else {
                return Err(bad_body("unary primitive in loop body requires 1 input"));
            };
            return Ok(self.push(BodyInst::Un(uop, a)));
        }
        let Some(bop) = map_bin_op(op) else {
            return Err(bad_body("unsupported primitive op in scalar loop body"));
        };
        let [a, b] = *in_slots else {
            return Err(bad_body("binary primitive in loop body requires 2 inputs"));
        };
        if matches!(bop, BodyBinOp::Div | BodyBinOp::Mod)
            && !is_safe_const_divisor(&self.insts, bop, b)
        {
            if !allow_fail || !self.kind.allows_fail() {
                return Err(bad_body(
                    "non-fallible loop body div/mod requires safe constant divisor",
                ));
            }
            self.has_guard_fail = true;
        }
        Ok(self.push(BodyInst::Bin(bop, a, b)))
    }

    fn lower_gamma(
        &mut self,
        branches: zed_zir::IdSpan,
        in_slots: &[u32],
        allow_fail: bool,
    ) -> Result<u32, LoopGenError> {
        let brs = self.module.gamma_branches(branches).unwrap_or(&[]);
        if brs.len() != 2 || in_slots.is_empty() {
            return Err(bad_body(
                "ZIR loop body Gamma requires 2 branches and a predicate",
            ));
        }
        let cond = in_slots[0];
        let forwarded = &in_slots[1..];
        let (br_false, br_true) = (brs[0], brs[1]);

        if let Some((fail_on_true, atom_id, live_br)) =
            detect_fail_arm(self.module, br_false, br_true)
        {
            if !allow_fail || !self.kind.allows_fail() {
                return Err(bad_body(
                    "failure-atom Gamma branch not allowed in non-fallible loop body",
                ));
            }
            self.has_guard_fail = true;
            self.push(BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            });
            self.bind_region_params(live_br, forwarded);
            return self.lower_region(live_br, allow_fail);
        }
        self.bind_region_params(br_true, forwarded);
        let then_val = self.lower_region(br_true, false)?;
        self.bind_region_params(br_false, forwarded);
        let else_val = self.lower_region(br_false, false)?;
        Ok(self.push(BodyInst::Select {
            cond,
            then_val,
            else_val,
        }))
    }

    fn bind_region_params(&mut self, rid: RegionId, forwarded: &[u32]) {
        if let Some(reg) = self.module.regions.get(rid) {
            for (&p, &slot) in reg.params.iter().zip(forwarded.iter()) {
                self.val_slots[p.index()] = Some(slot);
            }
        }
    }
}

fn detect_fail_arm(
    module: &ZirModule,
    br_false: RegionId,
    br_true: RegionId,
) -> Option<(bool, u32, RegionId)> {
    if let Some(atom_id) = branch_pure_const_atom(module, br_true) {
        return Some((true, atom_id, br_false));
    }
    if let Some(atom_id) = branch_pure_const_atom(module, br_false) {
        return Some((false, atom_id, br_true));
    }
    None
}

fn branch_pure_const_atom(module: &ZirModule, rid: RegionId) -> Option<u32> {
    let reg = module.regions.get(rid)?;
    if reg.results.len() != 1 || reg.nodes.len() != 1 {
        return None;
    }
    let nid = reg.nodes[0];
    let outs = module.node_outputs(nid)?;
    if outs.len() != 1 || outs[0] != reg.results[0] {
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

const fn map_un_op(op: PrimOp) -> Option<BodyUnOp> {
    match op {
        PrimOp::Neg => Some(BodyUnOp::Neg),
        PrimOp::Abs => Some(BodyUnOp::Abs),
        PrimOp::Not => Some(BodyUnOp::Not),
        PrimOp::BitNot => Some(BodyUnOp::BitNot),
        _ => None,
    }
}

const fn map_bin_op(op: PrimOp) -> Option<BodyBinOp> {
    match op {
        PrimOp::Add => Some(BodyBinOp::Add),
        PrimOp::Sub => Some(BodyBinOp::Sub),
        PrimOp::Mul => Some(BodyBinOp::Mul),
        PrimOp::Div => Some(BodyBinOp::Div),
        PrimOp::Mod => Some(BodyBinOp::Mod),
        PrimOp::Eq => Some(BodyBinOp::Eq),
        PrimOp::Ne => Some(BodyBinOp::Ne),
        PrimOp::Lt => Some(BodyBinOp::Lt),
        PrimOp::Le => Some(BodyBinOp::Le),
        PrimOp::Gt => Some(BodyBinOp::Gt),
        PrimOp::Ge => Some(BodyBinOp::Ge),
        PrimOp::And => Some(BodyBinOp::And),
        PrimOp::Or => Some(BodyBinOp::Or),
        PrimOp::Xor => Some(BodyBinOp::Xor),
        PrimOp::BitAnd => Some(BodyBinOp::BitAnd),
        PrimOp::BitOr => Some(BodyBinOp::BitOr),
        PrimOp::BitXor => Some(BodyBinOp::BitXor),
        PrimOp::Shl => Some(BodyBinOp::Shl),
        PrimOp::Shr => Some(BodyBinOp::Shr),
        _ => None,
    }
}

/// Validates `module` and extracts a verified [`LoopBodyProgram`] directly from `region`.
pub fn extract_loop_body(
    module: &ZirModule,
    region: RegionId,
    kind: LoopBodyKind,
    interner: &Interner,
) -> Result<LoopBodyProgram, LoopGenError> {
    validate_module(module).map_err(CodegenError::from)?;
    let module_alpha_digest = alpha_hash_module(module, interner).map_err(CodegenError::from)?;
    let Some(reg) = module.regions.get(region) else {
        return Err(LoopGenError::InvalidSpec {
            reason: "ZIR loop body region id out of bounds",
        });
    };
    if reg.params.len() != kind.expected_params() {
        return Err(LoopGenError::InvalidSpec {
            reason: "ZIR loop body parameter count does not match loop family",
        });
    }
    let mut ext = BodyExtractor {
        module,
        kind,
        insts: Vec::with_capacity(reg.params.len() + reg.nodes.len()),
        val_slots: vec![None; module.values.len()],
        has_guard_fail: false,
    };
    for (idx, &param) in reg.params.iter().enumerate() {
        let slot = ext.push(BodyInst::Param(idx as u32));
        ext.val_slots[param.index()] = Some(slot);
    }
    let result_slot = ext.lower_region(region, kind.allows_fail())?;
    let param_count = reg.params.len() as u32;
    let digest = compute_loop_body_digest(
        kind,
        param_count,
        &ext.insts,
        result_slot,
        ext.has_guard_fail,
        module_alpha_digest,
    );
    Ok(LoopBodyProgram {
        kind,
        param_count,
        insts: ext.insts,
        result_slot,
        has_guard_fail: ext.has_guard_fail,
        module_alpha_digest,
        digest,
    })
}

/// Classifies a loop plan AND binds a validated ZIR loop body from `body_ref`
/// directly into the resulting [`LoopGenPlan`] digest and Cranelift codegen lowering.
pub fn classify_loop_body_exec_plan(
    body_ref: ZirLoopBodyRef<'_>,
    theta: &ThetaLoopPlan,
    frames: &FrameWindowPlan,
    patch: Option<&PatchPlan>,
    splice: Option<&SplicePlan>,
    dep_spec: &LoopDependenceSpec,
    interner: &Interner,
) -> Result<LoopGenPlan, LoopGenError> {
    let mut plan = classify_loop_exec_plan(theta, frames, patch, splice, dep_spec, interner)?;
    let kind = LoopBodyKind::from_exec_plan(plan.exec_plan);
    let body = extract_loop_body(body_ref.module, body_ref.region, kind, interner)?;
    plan.digest = compute_loop_gen_digest_with_body(
        plan.exec_plan,
        plan.theta_digest,
        plan.frame_digest,
        plan.patch_digest,
        Some(body.digest),
    );
    plan.body = Some(body);
    Ok(plan)
}
