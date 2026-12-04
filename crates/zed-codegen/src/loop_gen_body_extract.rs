//! Fail-closed extractor lowering a validated ZIR scalar loop-body [`RegionId`]
//! into a flat content-addressed [`LoopBodyProgram`] or [`ThetaScalarBody`]
//! (`0` `unsafe`), strictly gated on `i64` overflow-elision and exact `Int`/`Bool`
//! operand type proofs.

use zed_ds::Id;
use zed_intern::Interner;
use zed_zir::{
    ConstVal, FrameWindowPlan, ModuleRcPlan, NodeId, NodeKind, PatchPlan, PrimOp, RegionId,
    SplicePlan, ThetaLoopPlan, ValueId, ValueOrigin, ZirModule, ZirType, alpha_hash_module,
    plan_module_rc, validate_module,
};

use crate::CodegenError;
use crate::abi_map::ValRepr;
use crate::loop_gen::{LoopDependenceSpec, LoopGenError, LoopGenPlan, classify_loop_exec_plan};
use crate::loop_gen_body::{
    BodyInst, LoopBodyKind, LoopBodyProgram, ZirLoopBodyRef, compute_loop_body_digest,
    compute_loop_gen_digest_with_body,
};
use crate::loop_gen_body_ssa::{BodyValType, ThetaScalarBody, map_bin_op, map_un_op};
use crate::loop_gen_exec::{check_scalar_bin_op, check_scalar_un_op, fits_i64_bounds};
use crate::proof_fold::domain_i128_bounds;
use crate::proof_opts::{ModuleOptPlan, analyze_module_opts};

const fn bad_body(reason: &'static str) -> LoopGenError {
    LoopGenError::InvalidSpec { reason }
}

fn edge_i64_bounds(module: &ZirModule, vid: ValueId) -> Option<(i128, i128)> {
    module
        .edge_fact(vid)?
        .domain
        .as_ref()
        .and_then(domain_i128_bounds)
        .filter(|&(lo, hi)| fits_i64_bounds(lo, hi))
}

struct BodyExtractor<'a> {
    module: &'a ZirModule,
    opt: &'a ModuleOptPlan,
    rc: &'a ModuleRcPlan,
    allows_fail: bool,
    capture_outer: bool,
    next_param_idx: u32,
    captures: Vec<ValueId>,
    insts: Vec<BodyInst>,
    slot_types: Vec<BodyValType>,
    slot_bounds: Vec<Option<(i128, i128)>>,
    val_slots: Vec<Option<u32>>,
    has_guard_fail: bool,
    in_select_branch: bool,
}

impl<'a> BodyExtractor<'a> {
    fn new(
        module: &'a ZirModule,
        opt: &'a ModuleOptPlan,
        rc: &'a ModuleRcPlan,
        allows_fail: bool,
        capture_outer: bool,
        param_count: usize,
        node_count: usize,
    ) -> Self {
        let cap = param_count + node_count;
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

    fn push(&mut self, inst: BodyInst, ty: BodyValType, bounds: Option<(i128, i128)>) -> u32 {
        let idx = self.insts.len() as u32;
        self.insts.push(inst);
        self.slot_types.push(ty);
        self.slot_bounds.push(bounds);
        idx
    }

    fn slot_of(&mut self, vid: ValueId) -> Result<u32, LoopGenError> {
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
            self.val_slots[vid.index()] = Some(slot);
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
        self.val_slots[vid.index()] = Some(slot);
        Ok(slot)
    }

    fn lower_region_nodes(&mut self, rid: RegionId, allow_fail: bool) -> Result<(), LoopGenError> {
        let reg = self
            .module
            .regions
            .get(rid)
            .ok_or(bad_body("ZIR loop body region id out of bounds"))?;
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
        for &nid in nodes {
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
            self.lower_node(nid, allow_fail)?;
        }
        Ok(())
    }

    fn lower_single_region(
        &mut self,
        rid: RegionId,
        allow_fail: bool,
    ) -> Result<u32, LoopGenError> {
        let reg = self
            .module
            .regions
            .get(rid)
            .ok_or(bad_body("ZIR loop body region id out of bounds"))?;
        if reg.results.len() != 1 {
            return Err(bad_body(
                "ZIR loop body region must yield exactly 1 scalar result",
            ));
        }
        self.lower_region_nodes(rid, allow_fail)?;
        self.slot_of(reg.results[0])
    }

    fn lower_node(&mut self, nid: NodeId, allow_fail: bool) -> Result<(), LoopGenError> {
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
        let slot = match node.kind {
            NodeKind::Const(cid) => self.lower_const(cid)?,
            NodeKind::Prim(op) => self.lower_prim(nid, op, &in_slots, allow_fail)?,
            NodeKind::Gamma { branches } => self.lower_gamma(branches, &in_slots, allow_fail)?,
            _ => return Err(bad_body("unsupported ZIR node kind in scalar loop body")),
        };
        self.val_slots[outputs[0].index()] = Some(slot);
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
            let inst = BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            };
            self.push(inst, BodyValType::Bool, None);
            self.bind_region_params(live_br, forwarded);
            return self.lower_single_region(live_br, allow_fail);
        }
        let prev = self.in_select_branch;
        self.in_select_branch = true;
        self.bind_region_params(br_true, forwarded);
        let then_val = self.lower_single_region(br_true, false)?;
        self.bind_region_params(br_false, forwarded);
        let else_val = self.lower_single_region(br_false, false)?;
        self.in_select_branch = prev;
        let ty = self.slot_types[then_val as usize];
        if ty != self.slot_types[else_val as usize] {
            return Err(bad_body("Gamma Select branch type mismatch"));
        }
        let nb = (ty == BodyValType::Int)
            .then(|| {
                self.slot_bounds[then_val as usize]
                    .zip(self.slot_bounds[else_val as usize])
                    .map(|((tlo, thi), (elo, ehi))| (tlo.min(elo), thi.max(ehi)))
            })
            .flatten();
        let sel = BodyInst::Select {
            cond,
            then_val,
            else_val,
        };
        Ok(self.push(sel, ty, nb))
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

/// Extracts a verified scalar loop body program from ZIR `region`, gating every
/// arithmetic and comparison op on proved `i64` non-overflow and exact scalar types.
pub fn extract_loop_body(
    module: &ZirModule,
    region: RegionId,
    kind: LoopBodyKind,
    interner: &Interner,
) -> Result<LoopBodyProgram, LoopGenError> {
    validate_module(module).map_err(CodegenError::from)?;
    let rc = plan_module_rc(module).map_err(CodegenError::from)?;
    let opt = analyze_module_opts(module, &rc, true);
    let alpha = alpha_hash_module(module, interner).map_err(CodegenError::from)?;
    let reg = module
        .regions
        .get(region)
        .ok_or(bad_body("region id oob"))?;
    if reg.params.len() != kind.expected_params() {
        return Err(bad_body("loop body param count mismatch"));
    }
    let mut ext = BodyExtractor::new(
        module,
        &opt,
        &rc,
        kind.allows_fail(),
        false,
        reg.params.len(),
        reg.nodes.len(),
    );
    for (idx, &param) in reg.params.iter().enumerate() {
        if module.edge_fact(param).map(|ef| &ef.ty) != Some(&ZirType::Int) {
            return Err(bad_body("loop body param must be Int"));
        }
        let b = edge_i64_bounds(module, param).ok_or(bad_body("loop param lacks i64 bounds"))?;
        ext.val_slots[param.index()] =
            Some(ext.push(BodyInst::Param(idx as u32), BodyValType::Int, Some(b)));
    }
    let res = ext.lower_single_region(region, kind.allows_fail())?;
    if ext.slot_types[res as usize] != BodyValType::Int {
        return Err(bad_body("loop body must yield Int"));
    }
    let pcnt = reg.params.len() as u32;
    let digest = compute_loop_body_digest(kind, pcnt, &ext.insts, res, ext.has_guard_fail, alpha);
    Ok(LoopBodyProgram {
        kind,
        param_count: pcnt,
        insts: ext.insts,
        result_slot: res,
        has_guard_fail: ext.has_guard_fail,
        module_alpha_digest: alpha,
        digest,
    })
}

pub(crate) fn try_extract_theta_scalar_body(
    module: &ZirModule,
    opt: &ModuleOptPlan,
    rc: &ModuleRcPlan,
    body: RegionId,
) -> Option<ThetaScalarBody> {
    if !opt.enabled {
        return None;
    }
    let reg = module.regions.get(body)?;
    if reg.results.len() != reg.params.len() + 1 {
        return None;
    }
    let mut ext = BodyExtractor::new(
        module,
        opt,
        rc,
        false,
        true,
        reg.params.len(),
        reg.nodes.len(),
    );
    let mut ptys = Vec::with_capacity(reg.params.len());
    for (idx, &pvid) in reg.params.iter().enumerate() {
        let (ty, bounds) = match opt.repr(pvid) {
            ValRepr::UnboxedI64 => (BodyValType::Int, Some(edge_i64_bounds(module, pvid)?)),
            ValRepr::UnboxedBool => (BodyValType::Bool, None),
            _ => return None,
        };
        ext.val_slots[pvid.index()] = Some(ext.push(BodyInst::Param(idx as u32), ty, bounds));
        ptys.push(ty);
    }
    ext.lower_region_nodes(body, false).ok()?;
    let (mut result_slots, mut result_types) = (
        Vec::with_capacity(reg.results.len()),
        Vec::with_capacity(reg.results.len()),
    );
    for (idx, &rv) in reg.results.iter().enumerate() {
        let slot = ext.slot_of(rv).ok()?;
        let ty = ext.slot_types[slot as usize];
        if ty
            != if idx == 0 {
                BodyValType::Bool
            } else {
                ptys[idx - 1]
            }
        {
            return None;
        }
        result_slots.push(slot);
        result_types.push(ty);
    }
    Some(ThetaScalarBody {
        insts: ext.insts,
        captures: ext.captures,
        result_slots,
        result_types,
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
