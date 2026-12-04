//! Verified scalar ZIR loop-body IR types, structural validation, and
//! content-addressed BLAKE3 digests (`0` `unsafe`).

use zed_hash::{Digest, Domain, Hasher};
use zed_zir::PatchTargetKind;

use crate::loop_gen::{LOOP_GEN_HASH_TAG, LoopExecPlan, LoopGenError};

/// Domain-separation tag for [`LoopBodyProgram`] BLAKE3 digests.
pub const LOOP_BODY_HASH_TAG: &str = "zed.codegen.loop_gen_body.v1";

/// Borrowed reference to a ZIR module and scalar loop-body [`zed_zir::RegionId`].
#[derive(Clone, Copy, Debug)]
pub struct ZirLoopBodyRef<'a> {
    /// Validated ZIR module containing the loop body.
    pub module: &'a zed_zir::ZirModule,
    /// Scalar loop-body region inside `module`.
    pub region: zed_zir::RegionId,
}

/// Loop-kernel family that a [`LoopBodyProgram`] is bound to.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopBodyKind {
    /// Guarded `k`-frame ring body `(prev1, prevk, step, var_idx) -> next`.
    DirectRing,
    /// 1D 3-point stencil body `(left, center, right) -> next | #atom`.
    Stencil1D,
    /// 2D wavefront cell body `(a_byte, b_byte, up, left, diag, r, c) -> cell`.
    Wavefront2D,
    /// Independent parallel patch body `(elem, idx) -> next | #atom`.
    ParallelPatch,
}

impl LoopBodyKind {
    /// Expected ZIR region parameter count for this loop family.
    #[must_use]
    pub const fn expected_params(self) -> usize {
        match self {
            Self::DirectRing => 4,
            Self::Stencil1D => 3,
            Self::Wavefront2D => 7,
            Self::ParallelPatch => 2,
        }
    }

    /// Whether this loop family supports failure-atom early exit (`GuardFail` / `#divByZero`).
    #[must_use]
    pub const fn allows_fail(self) -> bool {
        matches!(self, Self::Stencil1D | Self::ParallelPatch)
    }

    /// Maps a [`LoopExecPlan`] to its corresponding [`LoopBodyKind`].
    #[must_use]
    pub const fn from_exec_plan(plan: LoopExecPlan) -> Self {
        match plan {
            LoopExecPlan::DirectRingBuffer { .. } => Self::DirectRing,
            LoopExecPlan::Unswitched1DStencil { .. } => Self::Stencil1D,
            LoopExecPlan::Skewed2DWavefront { .. } => Self::Wavefront2D,
            LoopExecPlan::ParallelPatchUpdate { .. } => Self::ParallelPatch,
        }
    }

    const fn tag(self) -> u8 {
        match self {
            Self::DirectRing => 1,
            Self::Stencil1D => 2,
            Self::Wavefront2D => 3,
            Self::ParallelPatch => 4,
        }
    }
}

/// Pure scalar unary opcode lowered from ZIR [`zed_zir::PrimOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BodyUnOp {
    /// Wrapping two's-complement negation.
    Neg,
    /// Wrapping absolute value.
    Abs,
    /// Logical boolean negation (`x == 0 ? 1 : 0`).
    Not,
    /// Bitwise complement.
    BitNot,
}

/// Pure scalar binary opcode lowered from ZIR [`zed_zir::PrimOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BodyBinOp {
    /// Wrapping integer addition.
    Add,
    /// Wrapping integer subtraction.
    Sub,
    /// Wrapping integer multiplication.
    Mul,
    /// Euclidean integer division (guarded against zero and `i64::MIN div -1`).
    Div,
    /// Strictly positive Euclidean integer modulus (fails on `rhs <= 0`).
    Mod,
    /// Signed equality comparison (`0` or `1`).
    Eq,
    /// Signed inequality comparison (`0` or `1`).
    Ne,
    /// Signed less-than comparison (`0` or `1`).
    Lt,
    /// Signed less-than-or-equal comparison (`0` or `1`).
    Le,
    /// Signed greater-than comparison (`0` or `1`).
    Gt,
    /// Signed greater-than-or-equal comparison (`0` or `1`).
    Ge,
    /// Logical conjunction (`0` or `1`).
    And,
    /// Logical disjunction (`0` or `1`).
    Or,
    /// Logical exclusive-or (`0` or `1`).
    Xor,
    /// Bitwise AND.
    BitAnd,
    /// Bitwise OR.
    BitOr,
    /// Bitwise XOR.
    BitXor,
    /// Wrapping left shift (shift amount masked mod 64).
    Shl,
    /// Wrapping arithmetic right shift (shift amount masked mod 64).
    Shr,
}

/// Single instruction in a flat verified [`LoopBodyProgram`] arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BodyInst {
    /// Formal parameter slot `0..param_count`.
    Param(u32),
    /// Signed 64-bit integer constant.
    ConstInt(i64),
    /// Boolean constant (`0` or `1`).
    ConstBool(bool),
    /// Unary scalar operation on `slot`.
    Un(BodyUnOp, u32),
    /// Binary scalar operation on `(lhs_slot, rhs_slot)`.
    Bin(BodyBinOp, u32, u32),
    /// Branchless conditional selection `if cond != 0 { then_val } else { else_val }`.
    Select {
        /// Condition slot (`!= 0` selects `then_val`).
        cond: u32,
        /// Value slot when `cond != 0`.
        then_val: u32,
        /// Value slot when `cond == 0`.
        else_val: u32,
    },
    /// Early failure-atom guard firing when `(cond != 0) == fail_on_true`.
    GuardFail {
        /// Condition slot.
        cond: u32,
        /// Whether truthy (`true`) or falsy (`false`) condition triggers failure.
        fail_on_true: bool,
        /// Failure atom ID reported on abort.
        atom_id: u32,
    },
}

/// Validated, content-addressed scalar loop body extracted directly from a ZIR [`zed_zir::RegionId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopBodyProgram {
    /// Loop family this body was extracted and verified for.
    pub kind: LoopBodyKind,
    /// Number of formal parameters (`== kind.expected_params()`).
    pub param_count: u32,
    /// Flat topological instruction stream.
    pub insts: Vec<BodyInst>,
    /// Output slot index inside `insts`.
    pub result_slot: u32,
    /// True iff `insts` contains any early-exit failure guard or dynamic division check.
    pub has_guard_fail: bool,
    /// Canonical `alpha_hash_module` of the originating [`zed_zir::ZirModule`].
    pub module_alpha_digest: Digest,
    /// Framed `Domain::Zir` BLAKE3-256 digest binding the module alpha hash and body stream.
    pub digest: Digest,
}

impl LoopBodyProgram {
    /// Returns `true` iff `self.digest` matches [`compute_loop_body_digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.digest
            == compute_loop_body_digest(
                self.kind,
                self.param_count,
                &self.insts,
                self.result_slot,
                self.has_guard_fail,
                self.module_alpha_digest,
            )
    }

    /// Validates instruction index bounds and topological operand references.
    pub(crate) fn validate_structural(&self) -> Result<(), LoopGenError> {
        if (self.result_slot as usize) >= self.insts.len() {
            return Err(LoopGenError::InvalidSpec {
                reason: "loop body program result slot out of bounds",
            });
        }
        for (idx, &inst) in self.insts.iter().enumerate() {
            if !inst_operands_valid(self.param_count, idx, inst) {
                return Err(LoopGenError::InvalidSpec {
                    reason: "loop body program contains out-of-bounds instruction operand",
                });
            }
        }
        Ok(())
    }

    /// Validates all structural invariants of `self` against `exec_plan` fail-closed.
    pub(crate) fn validate_for_plan(&self, exec_plan: LoopExecPlan) -> Result<(), LoopGenError> {
        let expected_kind = LoopBodyKind::from_exec_plan(exec_plan);
        if self.kind != expected_kind
            || self.param_count as usize != expected_kind.expected_params()
        {
            return Err(LoopGenError::InvalidSpec {
                reason: "loop body program header does not match execution plan",
            });
        }
        self.validate_structural()?;
        for &inst in &self.insts {
            if !inst_plan_safe(self, inst) {
                return Err(LoopGenError::InvalidSpec {
                    reason: "loop body program contains malformed or unsafe instruction",
                });
            }
        }
        Ok(())
    }
}

/// Returns `true` iff `rhs_slot` holds a constant divisor that can never fail or trap for `op`.
pub(crate) fn is_safe_const_divisor(insts: &[BodyInst], op: BodyBinOp, rhs_slot: u32) -> bool {
    match (op, insts.get(rhs_slot as usize)) {
        (BodyBinOp::Div, Some(&BodyInst::ConstInt(d))) => d != 0 && d != -1,
        (BodyBinOp::Mod, Some(&BodyInst::ConstInt(d))) => d > 0,
        _ => false,
    }
}

fn inst_operands_valid(param_count: u32, idx: usize, inst: BodyInst) -> bool {
    match inst {
        BodyInst::Param(p) => p < param_count,
        BodyInst::ConstInt(_) | BodyInst::ConstBool(_) => true,
        BodyInst::Un(_, a) => (a as usize) < idx,
        BodyInst::Bin(_, a, b) => (a as usize) < idx && (b as usize) < idx,
        BodyInst::Select {
            cond,
            then_val,
            else_val,
        } => (cond as usize) < idx && (then_val as usize) < idx && (else_val as usize) < idx,
        BodyInst::GuardFail { cond, .. } => (cond as usize) < idx,
    }
}

fn inst_plan_safe(body: &LoopBodyProgram, inst: BodyInst) -> bool {
    match inst {
        BodyInst::Bin(op @ (BodyBinOp::Div | BodyBinOp::Mod), _, b) => {
            body.kind.allows_fail() || is_safe_const_divisor(&body.insts, op, b)
        }
        BodyInst::GuardFail { .. } => body.kind.allows_fail(),
        _ => true,
    }
}

/// Computes the deterministic framed `Domain::Zir` BLAKE3-256 digest of a [`LoopBodyProgram`].
#[must_use]
pub fn compute_loop_body_digest(
    kind: LoopBodyKind,
    param_count: u32,
    insts: &[BodyInst],
    result_slot: u32,
    has_guard_fail: bool,
    module_alpha_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(LOOP_BODY_HASH_TAG);
    h.write_u8(kind.tag());
    h.write_u32(param_count);
    h.write_u32(result_slot);
    h.write_bool(has_guard_fail);
    h.write_bytes(module_alpha_digest.as_bytes());
    h.write_u64(insts.len() as u64);
    for &inst in insts {
        hash_body_inst(&mut h, inst);
    }
    h.finish()
}

fn hash_body_inst(h: &mut Hasher, inst: BodyInst) {
    match inst {
        BodyInst::Param(i) => {
            h.write_u8(1);
            h.write_u32(i);
        }
        BodyInst::ConstInt(v) => {
            h.write_u8(2);
            h.write_u64(v as u64);
        }
        BodyInst::ConstBool(b) => {
            h.write_u8(3);
            h.write_bool(b);
        }
        BodyInst::Un(op, a) => {
            h.write_u8(4);
            h.write_u8(un_op_tag(op));
            h.write_u32(a);
        }
        BodyInst::Bin(op, a, b) => {
            h.write_u8(5);
            h.write_u8(bin_op_tag(op));
            h.write_u32(a);
            h.write_u32(b);
        }
        BodyInst::Select {
            cond,
            then_val,
            else_val,
        } => {
            h.write_u8(6);
            h.write_u32(cond);
            h.write_u32(then_val);
            h.write_u32(else_val);
        }
        BodyInst::GuardFail {
            cond,
            fail_on_true,
            atom_id,
        } => {
            h.write_u8(7);
            h.write_u32(cond);
            h.write_bool(fail_on_true);
            h.write_u32(atom_id);
        }
    }
}

const fn un_op_tag(op: BodyUnOp) -> u8 {
    match op {
        BodyUnOp::Neg => 1,
        BodyUnOp::Abs => 2,
        BodyUnOp::Not => 3,
        BodyUnOp::BitNot => 4,
    }
}

const fn bin_op_tag(op: BodyBinOp) -> u8 {
    match op {
        BodyBinOp::Add => 1,
        BodyBinOp::Sub => 2,
        BodyBinOp::Mul => 3,
        BodyBinOp::Div => 4,
        BodyBinOp::Mod => 5,
        BodyBinOp::Eq => 6,
        BodyBinOp::Ne => 7,
        BodyBinOp::Lt => 8,
        BodyBinOp::Le => 9,
        BodyBinOp::Gt => 10,
        BodyBinOp::Ge => 11,
        BodyBinOp::And => 12,
        BodyBinOp::Or => 13,
        BodyBinOp::Xor => 14,
        BodyBinOp::BitAnd => 15,
        BodyBinOp::BitOr => 16,
        BodyBinOp::BitXor => 17,
        BodyBinOp::Shl => 18,
        BodyBinOp::Shr => 19,
    }
}

/// Computes the deterministic framed `Domain::Zir` BLAKE3-256 digest of a [`crate::LoopGenPlan`].
#[must_use]
pub fn compute_loop_gen_digest(
    exec_plan: LoopExecPlan,
    theta_digest: Digest,
    frame_digest: Digest,
    patch_digest: Option<Digest>,
) -> Digest {
    compute_loop_gen_digest_with_body(exec_plan, theta_digest, frame_digest, patch_digest, None)
}

/// Computes the deterministic framed `Domain::Zir` BLAKE3-256 digest of a [`crate::LoopGenPlan`]
/// optionally cryptographically bound to a [`LoopBodyProgram`] digest.
#[must_use]
pub fn compute_loop_gen_digest_with_body(
    exec_plan: LoopExecPlan,
    theta_digest: Digest,
    frame_digest: Digest,
    patch_digest: Option<Digest>,
    body_digest: Option<Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(LOOP_GEN_HASH_TAG);
    h.write_bytes(theta_digest.as_bytes());
    h.write_bytes(frame_digest.as_bytes());
    h.write_option(patch_digest.as_ref(), |h, d| h.write_bytes(d.as_bytes()));
    hash_exec_plan(&mut h, exec_plan);
    if let Some(bd) = body_digest {
        h.write_u8(1);
        h.write_bytes(bd.as_bytes());
    }
    h.finish()
}

fn hash_exec_plan(h: &mut Hasher, exec_plan: LoopExecPlan) {
    match exec_plan {
        LoopExecPlan::DirectRingBuffer {
            var_count,
            max_lookback,
            sentinel_depth,
            peeled_steps,
        } => {
            h.write_u8(1);
            h.write_u64(var_count as u64);
            h.write_u32(max_lookback);
            h.write_u32(sentinel_depth);
            h.write_u32(peeled_steps);
        }
        LoopExecPlan::Unswitched1DStencil {
            width,
            halo,
            weights,
            divisor,
            fail_threshold,
        } => {
            h.write_u8(2);
            h.write_u64(width as u64);
            h.write_u32(halo.max_lookback);
            h.write_u64(halo.left_halo as u64);
            h.write_u64(halo.right_halo as u64);
            for w in weights {
                h.write_u64(w as u64);
            }
            h.write_u64(divisor as u64);
            h.write_option(fail_threshold.as_ref(), |h, &(lim, atom)| {
                h.write_u64(lim as u64);
                h.write_u32(atom);
            });
        }
        LoopExecPlan::Skewed2DWavefront {
            rows,
            cols,
            schedule,
        } => {
            h.write_u8(3);
            h.write_u64(rows as u64);
            h.write_u64(cols as u64);
            h.write_u64(schedule.a as u64);
            h.write_u64(schedule.b as u64);
            h.write_u64(schedule.min_wave_step as u64);
            h.write_u64(schedule.tile_rows as u64);
            h.write_u64(schedule.tile_cols as u64);
        }
        LoopExecPlan::ParallelPatchUpdate {
            len,
            target,
            scale,
            bias,
            fail_on_val,
        } => {
            h.write_u8(4);
            h.write_u64(len as u64);
            h.write_u8(target_tag(target));
            h.write_u64(scale as u64);
            h.write_u64(bias as u64);
            h.write_option(fail_on_val.as_ref(), |h, &(bad, atom)| {
                h.write_u64(bad as u64);
                h.write_u32(atom);
            });
        }
    }
}

const fn target_tag(target: PatchTargetKind) -> u8 {
    match target {
        PatchTargetKind::Map => 1,
        PatchTargetKind::RankArray => 2,
        PatchTargetKind::Seq => 3,
        PatchTargetKind::FunctionOverride => 4,
    }
}
