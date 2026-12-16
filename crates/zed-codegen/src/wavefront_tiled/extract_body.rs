//! Scalar ZIR expression lowerer for declarative 2D wavefront family bodies
//! (`col0` initializer and `(i, j)` recurrence cell body -> `LoopBodyProgram`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::abi_map::ValRepr;
use crate::loop_gen_body::{BodyBinOp, BodyInst, BodyUnOp, is_safe_const_divisor};
use crate::proof_opts::ModuleOptPlan;
use crate::wavefront_tiled::unswitch::SeqElemKind;

use super::extract::{SeqInputBinding, const_bool, const_int, is_array_of_int, prim_node};

#[path = "extract_norm.rs"]
pub(super) mod norm;

use norm::{is_var_minus_one_aliased, resolve_alias, strip_sub_zero};

pub(super) struct BodyLowerCtx<'a> {
    pub(super) zir: &'a ZirModule,
    pub(super) opt: &'a ModuleOptPlan,
    pub(super) obody_regs: &'a zed_hash::FastHashSet<RegionId>,
    pub(super) aliases: &'a FastHashMap<ValueId, ValueId>,
    pub(super) i_val: ValueId,
    pub(super) j_val: Option<ValueId>,
    pub(super) prev_row: Option<ValueId>,
    pub(super) cur_row: Option<ValueId>,
    pub(super) base_params: u32,
    pub(super) a_seq: Option<SeqInputBinding>,
    pub(super) b_seq: Option<SeqInputBinding>,
    pub(super) extra_vals: &'a mut Vec<ValueId>,
    pub(super) insts: Vec<BodyInst>,
    pub(super) memo: FastHashMap<ValueId, u32>,
    pub(super) unboxed_all: bool,
    pub(super) has_non_additive_dp_op: bool,
    pub(super) dp_tainted: Vec<bool>,
}

impl<'a> BodyLowerCtx<'a> {
    fn push(&mut self, inst: BodyInst, tainted: bool) -> u32 {
        let idx = self.insts.len() as u32;
        self.insts.push(inst);
        self.dp_tainted.push(tainted);
        idx
    }

    fn is_outer_invariant(&self, vid: ValueId) -> bool {
        let Some(val) = self.zir.values.get(vid) else {
            return false;
        };
        !self.obody_regs.contains(&val.region)
    }

    fn bind_extra(&mut self, vid: ValueId) -> Option<u32> {
        let fact = self.zir.edge_fact(vid)?;
        if !matches!(fact.ty, ZirType::Int | ZirType::Bool) {
            return None;
        }
        let pos = if let Some(p) = self.extra_vals.iter().position(|&v| v == vid) {
            p
        } else {
            if self.extra_vals.len() >= 16 {
                return None;
            }
            let p = self.extra_vals.len();
            self.extra_vals.push(vid);
            p
        };
        let slot = self.push(BodyInst::Param(self.base_params + pos as u32), false);
        self.memo.insert(vid, slot);
        Some(slot)
    }

    fn match_seq_get(
        &mut self,
        arr: ValueId,
        idx: ValueId,
        op: PrimOp,
        def: Option<i64>,
    ) -> Option<u32> {
        if !self.is_outer_invariant(arr) {
            return None;
        }
        let kind = match op {
            PrimOp::ArrayGet if is_array_of_int(self.zir, arr) => SeqElemKind::I64,
            PrimOp::BytesGet => SeqElemKind::U8,
            _ => return None,
        };
        if is_var_minus_one_aliased(self.zir, self.aliases, idx, self.i_val) {
            let bind = SeqInputBinding {
                value: arr,
                kind,
                default_val: def,
            };
            match self.a_seq {
                None => self.a_seq = Some(bind),
                Some(prev) if prev == bind => {}
                Some(_) => return None,
            }
            return Some(self.push(BodyInst::Param(0), false));
        }
        if let Some(jv) = self.j_val
            && is_var_minus_one_aliased(self.zir, self.aliases, idx, jv)
        {
            let bind = SeqInputBinding {
                value: arr,
                kind,
                default_val: def,
            };
            match self.b_seq {
                None => self.b_seq = Some(bind),
                Some(prev) if prev == bind => {}
                Some(_) => return None,
            }
            return Some(self.push(BodyInst::Param(1), false));
        }
        None
    }

    fn try_else_seq_get(
        &mut self,
        nid: NodeId,
        body: RegionId,
        arms: zed_zir::IdSpan,
        default_arm: Option<RegionId>,
    ) -> Option<u32> {
        let fwd_ins = self.zir.node_inputs(nid).unwrap_or(&[]);
        let breg = self.zir.regions.get(body)?;
        if breg.results.len() != 1 || breg.params.len() != fwd_ins.len() {
            return None;
        }
        let resolve = |v: ValueId| -> ValueId {
            let mapped = breg
                .params
                .iter()
                .position(|&p| p == v)
                .map_or(v, |idx| fwd_ins[idx]);
            resolve_alias(self.aliases, mapped)
        };
        let (_, op, ins) = prim_node(self.zir, breg.results[0])?;
        if ins.len() != 2 || !matches!(op, PrimOp::ArrayGet | PrimOp::BytesGet) {
            return None;
        }
        let (arr_v, idx_v) = (resolve(ins[0]), resolve(ins[1]));
        let arm_list = self.zir.else_arms(arms).unwrap_or(&[]);
        let fallback_reg = if arm_list.len() == 1 && default_arm.is_none() {
            arm_list[0].handler
        } else if arm_list.is_empty() {
            default_arm?
        } else {
            return None;
        };
        let freg = self.zir.regions.get(fallback_reg)?;
        if freg.results.len() != 1 {
            return None;
        }
        let def_k = const_int(self.zir, freg.results[0])?;
        self.match_seq_get(arr_v, idx_v, op, Some(def_k))
    }

    pub(super) fn lower_val(
        &mut self,
        vid: ValueId,
        env: &FastHashMap<ValueId, u32>,
    ) -> Option<u32> {
        let vid = resolve_alias(self.aliases, vid);
        if let Some(&s) = env.get(&vid) {
            return Some(s);
        }
        if let Some(&s) = self.memo.get(&vid) {
            return Some(s);
        }
        if vid == self.i_val {
            let p = if self.base_params == 1 { 0 } else { 5 };
            let s = self.push(BodyInst::Param(p), false);
            self.memo.insert(vid, s);
            return Some(s);
        }
        if self.j_val == Some(vid) {
            let s = self.push(BodyInst::Param(6), false);
            self.memo.insert(vid, s);
            return Some(s);
        }
        if let Some(k) = const_int(self.zir, vid) {
            let s = self.push(BodyInst::ConstInt(k), false);
            self.memo.insert(vid, s);
            return Some(s);
        }
        if let Some(b) = const_bool(self.zir, vid) {
            let s = self.push(BodyInst::ConstBool(b), false);
            self.memo.insert(vid, s);
            return Some(s);
        }
        if self.is_outer_invariant(vid) {
            return self.bind_extra(vid);
        }
        let ValueOrigin::NodeOutput { node, index: 0 } = self.zir.values.get(vid)?.origin else {
            return None;
        };
        let kind = self.zir.nodes.get(node)?.kind;
        if !matches!(
            self.opt.repr(vid),
            ValRepr::UnboxedI64 | ValRepr::UnboxedBool
        ) {
            self.unboxed_all = false;
        }
        let slot = match kind {
            NodeKind::Prim(op) => self.lower_prim(node, op, env)?,
            NodeKind::Gamma { branches } => self.lower_gamma(node, branches, env)?,
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.try_else_seq_get(node, body, arms, default_arm)?,
            _ => return None,
        };
        self.memo.insert(vid, slot);
        Some(slot)
    }

    fn lower_prim(
        &mut self,
        nid: NodeId,
        op: PrimOp,
        env: &FastHashMap<ValueId, u32>,
    ) -> Option<u32> {
        let ins = self.zir.node_inputs(nid)?;
        if matches!(op, PrimOp::ArrayGet | PrimOp::BytesGet) && ins.len() == 2 {
            let arr_v = resolve_alias(self.aliases, ins[0]);
            let idx_v = strip_sub_zero(self.zir, self.aliases, ins[1]);
            if op == PrimOp::ArrayGet
                && let (Some(pr), Some(cr), Some(jv)) = (self.prev_row, self.cur_row, self.j_val)
            {
                if arr_v == pr && idx_v == jv {
                    return Some(self.push(BodyInst::Param(2), true));
                }
                if arr_v == cr && is_var_minus_one_aliased(self.zir, self.aliases, idx_v, jv) {
                    return Some(self.push(BodyInst::Param(3), true));
                }
                if arr_v == pr && is_var_minus_one_aliased(self.zir, self.aliases, idx_v, jv) {
                    return Some(self.push(BodyInst::Param(4), true));
                }
            }
            return self.match_seq_get(arr_v, idx_v, op, None);
        }
        let un = match op {
            PrimOp::Neg => Some(BodyUnOp::Neg),
            PrimOp::Abs => Some(BodyUnOp::Abs),
            PrimOp::Not => Some(BodyUnOp::Not),
            PrimOp::BitNot => Some(BodyUnOp::BitNot),
            _ => None,
        };
        if let Some(uop) = un {
            if ins.len() != 1 {
                return None;
            }
            let a = self.lower_val(ins[0], env)?;
            let t = self.dp_tainted[a as usize];
            return Some(self.push(BodyInst::Un(uop, a), t));
        }
        let bin = map_bin_op(op)?;
        if ins.len() != 2 {
            return None;
        }
        let a = self.lower_val(ins[0], env)?;
        let b = self.lower_val(ins[1], env)?;
        if matches!(bin, BodyBinOp::Div | BodyBinOp::Mod)
            && !is_safe_const_divisor(&self.insts, bin, b)
        {
            return None;
        }
        let ta = self.dp_tainted[a as usize];
        let tb = self.dp_tainted[b as usize];
        if (ta || tb)
            && matches!(
                bin,
                BodyBinOp::Mul | BodyBinOp::Shl | BodyBinOp::Div | BodyBinOp::Mod
            )
        {
            self.has_non_additive_dp_op = true;
        }
        if (ta && tb) && matches!(bin, BodyBinOp::Add | BodyBinOp::Sub) {
            // Adding two DP neighbors (e.g. grid path sum) can grow exponentially unless unboxed-proven.
            self.has_non_additive_dp_op = true;
        }
        if (ta ^ tb) && matches!(bin, BodyBinOp::Add | BodyBinOp::Sub) {
            let other = if ta { b } else { a };
            if let BodyInst::ConstInt(k) = self.insts[other as usize]
                && k.unsigned_abs() > 1_000_000
            {
                self.has_non_additive_dp_op = true;
            }
        }
        let res_t = ta || tb;
        Some(self.push(BodyInst::Bin(bin, a, b), res_t))
    }

    fn lower_gamma(
        &mut self,
        nid: NodeId,
        branches: zed_zir::IdSpan,
        env: &FastHashMap<ValueId, u32>,
    ) -> Option<u32> {
        let brs = self.zir.gamma_branches(branches)?;
        let ins = self.zir.node_inputs(nid)?;
        if brs.len() != 2 || ins.is_empty() {
            return None;
        }
        let cond = self.lower_val(ins[0], env)?;
        let mut fwd = Vec::with_capacity(ins.len() - 1);
        for &iv in &ins[1..] {
            fwd.push(self.lower_val(iv, env)?);
        }
        let r_false = self.zir.regions.get(brs[0])?;
        let r_true = self.zir.regions.get(brs[1])?;
        if r_false.results.len() != 1
            || r_true.results.len() != 1
            || r_false.params.len() != fwd.len()
            || r_true.params.len() != fwd.len()
        {
            return None;
        }
        let mut env_f = env.clone();
        for (&p, &s) in r_false.params.iter().zip(&fwd) {
            env_f.insert(p, s);
        }
        let else_val = self.lower_val(r_false.results[0], &env_f)?;
        let mut env_t = env.clone();
        for (&p, &s) in r_true.params.iter().zip(&fwd) {
            env_t.insert(p, s);
        }
        let then_val = self.lower_val(r_true.results[0], &env_t)?;
        let t = self.dp_tainted[then_val as usize] || self.dp_tainted[else_val as usize];
        Some(self.push(
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            },
            t,
        ))
    }
}

fn map_bin_op(op: PrimOp) -> Option<BodyBinOp> {
    Some(match op {
        PrimOp::Add => BodyBinOp::Add,
        PrimOp::Sub => BodyBinOp::Sub,
        PrimOp::Mul => BodyBinOp::Mul,
        PrimOp::Div => BodyBinOp::Div,
        PrimOp::Mod => BodyBinOp::Mod,
        PrimOp::Eq => BodyBinOp::Eq,
        PrimOp::Ne => BodyBinOp::Ne,
        PrimOp::Lt => BodyBinOp::Lt,
        PrimOp::Le => BodyBinOp::Le,
        PrimOp::Gt => BodyBinOp::Gt,
        PrimOp::Ge => BodyBinOp::Ge,
        PrimOp::And => BodyBinOp::And,
        PrimOp::Or => BodyBinOp::Or,
        PrimOp::Xor => BodyBinOp::Xor,
        PrimOp::BitAnd => BodyBinOp::BitAnd,
        PrimOp::BitOr => BodyBinOp::BitOr,
        PrimOp::BitXor => BodyBinOp::BitXor,
        PrimOp::Shl => BodyBinOp::Shl,
        PrimOp::Shr => BodyBinOp::Shr,
        _ => return None,
    })
}
