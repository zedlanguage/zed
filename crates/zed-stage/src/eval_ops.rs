//! Pure R1 scalar/prelude operations, `zed-kernel` value conversion, metered
//! kernel evaluation entrypoints, lexical scope frames, and labeled call
//! argument binding (delegating arithmetic and prelude semantics directly to
//! [`crate::eval_r1_kernel`] -> `zed-kernel`).

use zed_check::lit::{parse_float_lexeme, parse_int_lexeme};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF32, CanonF64, Int};
use zed_syntax::ast::{BinOp, CallArg, UnaryOp};
use zed_types::FloatKind;
use zed_zir::{ConstVal, PrimOp, ValueId};

use crate::StageLimits;
pub use crate::eval_cache::PeCache;
use crate::eval_r1::PeEvalOutcome;
use crate::eval_r1::ResidualReason;
use crate::eval_r1_kernel::{
    eval_binary_metered, eval_kernel_term_metered_with_atoms, eval_prelude_metered,
    eval_surface_eq_kernel, eval_unary_metered, synthetic_builtin_atoms,
};

/// Converts a `zed-kernel` [`Value`] to a ZIR [`ConstVal`] when representable.
#[must_use]
pub fn kernel_value_to_const(val: &Value) -> Option<ConstVal> {
    match val {
        Value::Unit => Some(ConstVal::Unit),
        Value::Bool(b) => Some(ConstVal::Bool(*b)),
        Value::Int(n) => Some(ConstVal::Int(n.clone())),
        Value::Rat(r) => Some(ConstVal::Rat(r.clone())),
        Value::F64(f) => Some(ConstVal::F64(*f)),
        Value::Str(s) => Some(ConstVal::Str(s.clone())),
        Value::Bytes(b) => Some(ConstVal::Bytes(b.clone())),
        Value::Atom { name, payload } if payload.is_empty() => Some(ConstVal::Atom(*name)),
        _ => None,
    }
}

/// Converts a ZIR [`ConstVal`] into a `zed-kernel` [`Value`].
#[must_use]
pub fn const_to_kernel_value(val: &ConstVal) -> Value {
    match val {
        ConstVal::Unit => Value::Unit,
        ConstVal::Bool(b) => Value::Bool(*b),
        ConstVal::Int(n) => Value::Int(n.clone()),
        ConstVal::Rat(r) => Value::Rat(r.clone()),
        ConstVal::F64(f) => Value::F64(*f),
        ConstVal::F32(f) => Value::F64(CanonF64::new(f64::from(f.get()))),
        ConstVal::Str(s) => Value::Str(s.clone()),
        ConstVal::Bytes(b) => Value::Bytes(b.clone()),
        ConstVal::Atom(sym) => Value::atom(*sym),
    }
}

/// Evaluates a `zed-kernel` [`zed_kernel::TermId`] under [`StageLimits`]
/// `(W, M)` for direct differential checking and kernel-backed PE.
#[must_use]
pub fn eval_kernel_term_metered(
    arena: &zed_kernel::TermArena,
    root: zed_kernel::TermId,
    interner: &mut Interner,
    limits: StageLimits,
) -> PeEvalOutcome {
    let atoms = BuiltinAtoms::from_interner(interner);
    eval_kernel_term_metered_with_atoms(arena, root, atoms, limits)
}

/// Estimates heap/word footprint of `val` in bytes in strict `O(1)` time for
/// `StageLimits::mem_limit_bytes`.
#[must_use]
pub fn const_val_mem_bytes(val: &ConstVal) -> usize {
    match val {
        ConstVal::Unit
        | ConstVal::Bool(_)
        | ConstVal::F64(_)
        | ConstVal::F32(_)
        | ConstVal::Atom(_) => 16,
        ConstVal::Int(n) => int_mem_bytes(n),
        ConstVal::Rat(r) => 32 + int_payload_bytes(r.num_ref()) + int_payload_bytes(r.den_ref()),
        ConstVal::Str(s) => 24 + s.len(),
        ConstVal::Bytes(b) => 24 + b.len(),
    }
}

fn int_payload_bytes(n: &Int) -> usize {
    let bytes = (n.bit_len() as usize).div_ceil(8) + usize::from(n.is_negative());
    if n.as_small().is_some() {
        bytes
    } else {
        24 + bytes
    }
}

fn int_mem_bytes(n: &Int) -> usize {
    16 + int_payload_bytes(n)
}

/// Step and live-byte resource budget enforcing [`StageLimits`] `(W, M)` inside `eval_r1`.
pub(crate) struct EvalBudget {
    steps_used: u64,
    work_limit: u64,
    pub(crate) mem_used: usize,
    mem_limit: usize,
}

impl EvalBudget {
    pub(crate) const fn new(limits: StageLimits) -> Self {
        Self {
            steps_used: 0,
            work_limit: limits.work_limit,
            mem_used: 0,
            mem_limit: limits.mem_limit_bytes,
        }
    }

    pub(crate) fn tick(&mut self) -> Result<(), ResidualReason> {
        self.steps_used = self.steps_used.saturating_add(1);
        if self.steps_used > self.work_limit {
            Err(ResidualReason::WorkLimitExceeded)
        } else {
            Ok(())
        }
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> Result<(), ResidualReason> {
        self.mem_used = self.mem_used.saturating_add(bytes);
        if self.mem_used > self.mem_limit {
            Err(ResidualReason::MemoryLimitExceeded)
        } else {
            Ok(())
        }
    }

    pub(crate) fn release_bytes(&mut self, bytes: usize) {
        self.mem_used = self.mem_used.saturating_sub(bytes);
    }

    pub(crate) fn charge_val(&mut self, val: &ConstVal) -> Result<(), ResidualReason> {
        self.charge_bytes(const_val_mem_bytes(val))
    }

    pub(crate) fn release_val(&mut self, val: &ConstVal) {
        self.release_bytes(const_val_mem_bytes(val));
    }

    pub(crate) fn max_pow_bits(&self) -> u64 {
        let rem = self.mem_limit.saturating_sub(self.mem_used);
        let payload = rem.saturating_sub(16);
        (payload as u64)
            .saturating_mul(8)
            .min(zed_num::DEFAULT_POW_MAX_BITS)
    }

    pub(crate) fn remaining_kernel_limits(&self) -> StageLimits {
        let rem_steps = self.work_limit.saturating_sub(self.steps_used);
        StageLimits {
            work_limit: rem_steps.saturating_mul(8).max(8),
            mem_limit_bytes: self.mem_limit.saturating_sub(self.mem_used),
        }
    }
}

/// Lexically scoped call and block environment frames for `eval_r1`, tracking
/// exact live value bytes per frame for [`StageLimits::mem_limit_bytes`].
pub(crate) struct ScopeFrames {
    env_stack: Vec<FastHashMap<SymId, ConstVal>>,
    frame_bytes: Vec<usize>,
    call_bases: Vec<usize>,
}

impl ScopeFrames {
    pub(crate) fn new() -> Self {
        Self {
            env_stack: vec![FastHashMap::default()],
            frame_bytes: vec![0],
            call_bases: vec![0],
        }
    }

    pub(crate) fn push_block(&mut self) {
        self.env_stack.push(FastHashMap::default());
        self.frame_bytes.push(0);
    }

    pub(crate) fn pop_block(&mut self) -> usize {
        let base = self.call_bases.last().copied().unwrap_or(0);
        if self.env_stack.len() > base + 1 {
            let _ = self.env_stack.pop();
            self.frame_bytes.pop().unwrap_or(0)
        } else {
            0
        }
    }

    pub(crate) fn push_call(&mut self, frame: FastHashMap<SymId, ConstVal>, bytes: usize) {
        self.call_bases.push(self.env_stack.len());
        self.env_stack.push(frame);
        self.frame_bytes.push(bytes);
    }

    pub(crate) fn pop_call(&mut self) -> usize {
        if let Some(base) = self.call_bases.pop() {
            self.env_stack.truncate(base);
            self.frame_bytes.drain(base..).sum()
        } else {
            0
        }
    }

    /// Binds `sym = val` in the active lexical frame, returning bytes released
    /// (the overwritten prior binding, or `new_bytes` if no frame exists).
    pub(crate) fn bind_local(&mut self, sym: SymId, val: ConstVal, new_bytes: usize) -> usize {
        if let (Some(frame), Some(total)) = (self.env_stack.last_mut(), self.frame_bytes.last_mut())
        {
            let old_bytes = frame
                .insert(sym, val)
                .map_or(0, |old| const_val_mem_bytes(&old));
            *total = total.saturating_sub(old_bytes).saturating_add(new_bytes);
            old_bytes
        } else {
            new_bytes
        }
    }

    pub(crate) fn lookup_local(&self, sym: SymId) -> Option<&ConstVal> {
        let base = self.call_bases.last().copied().unwrap_or(0);
        for scope in self.env_stack[base..].iter().rev() {
            if let Some(v) = scope.get(&sym) {
                return Some(v);
            }
        }
        None
    }
}

/// Maps positional and labeled call arguments to formal parameter slots,
/// leaving omitted parameters as `None` for callee default evaluation.
pub(crate) fn match_call_args_partial(
    param_names: &[SymId],
    ast_args: &[CallArg],
    arg_vals: Vec<ConstVal>,
) -> Result<Vec<Option<ConstVal>>, ResidualReason> {
    if ast_args.len() != arg_vals.len() {
        return Err(ResidualReason::RuntimeFailure);
    }
    let mut assigned: Vec<Option<ConstVal>> = vec![None; param_names.len()];
    let mut next_pos = 0usize;
    for (call_arg, val) in ast_args.iter().zip(arg_vals) {
        let slot = if let Some(label) = call_arg.label {
            param_names
                .iter()
                .position(|&p| p == label)
                .ok_or(ResidualReason::RuntimeFailure)?
        } else {
            while next_pos < assigned.len() && assigned[next_pos].is_some() {
                next_pos += 1;
            }
            if next_pos >= assigned.len() {
                return Err(ResidualReason::RuntimeFailure);
            }
            let idx = next_pos;
            next_pos += 1;
            idx
        };
        if assigned[slot].is_some() {
            return Err(ResidualReason::RuntimeFailure);
        }
        assigned[slot] = Some(val);
    }
    Ok(assigned)
}

/// IEEE 754 surface equality delegated directly to `zed-kernel` (`-0.0 == +0.0`, `NaN != NaN`).
#[must_use]
pub(crate) fn const_surface_eq(a: &ConstVal, b: &ConstVal) -> bool {
    eval_surface_eq_kernel(a, b)
}

/// Evaluates a pure prelude function via `zed-kernel` under default stage limits.
pub(crate) fn eval_prelude_const(
    name: &str,
    args: &[ConstVal],
) -> Result<ConstVal, ResidualReason> {
    eval_prelude_metered(
        name,
        args,
        None,
        synthetic_builtin_atoms(),
        StageLimits::default(),
        zed_num::DEFAULT_POW_MAX_BITS,
    )
}

pub(crate) fn parse_int_const(interner: &Interner, sym: SymId) -> Result<ConstVal, ResidualReason> {
    let raw = interner
        .resolve(sym)
        .ok_or(ResidualReason::RuntimeFailure)?;
    parse_int_lexeme(raw, false)
        .map(ConstVal::Int)
        .ok_or(ResidualReason::RuntimeFailure)
}

pub(crate) fn parse_float_const(
    interner: &Interner,
    sym: SymId,
) -> Result<ConstVal, ResidualReason> {
    let raw = interner
        .resolve(sym)
        .ok_or(ResidualReason::RuntimeFailure)?;
    let (f, kind) = parse_float_lexeme(raw, false).ok_or(ResidualReason::RuntimeFailure)?;
    Ok(match kind {
        FloatKind::F32 => ConstVal::F32(CanonF32::new(f as f32)),
        _ => ConstVal::F64(CanonF64::new(f)),
    })
}

pub(crate) fn apply_unary(op: UnaryOp, val: ConstVal) -> Result<ConstVal, ResidualReason> {
    eval_unary_metered(op, val, synthetic_builtin_atoms(), StageLimits::default())
}

pub(crate) fn apply_binary(
    op: BinOp,
    lhs: ConstVal,
    rhs: ConstVal,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    eval_binary_metered(
        op,
        lhs,
        rhs,
        synthetic_builtin_atoms(),
        StageLimits::default(),
        max_pow_bits,
    )
}

/// Shared scalar [`PrimOp`] constant folder used by `residual.rs` so ZIR folding
/// stays 100% consistent with `zed-kernel` (`div_euclid`, `rem_positive`, IEEE 754 `==`, `Pow`).
pub(crate) fn eval_zir_prim_const<'a>(
    op: PrimOp,
    ins: &[ValueId],
    lookup: impl Fn(ValueId) -> Option<&'a ConstVal>,
    max_pow_bits: u64,
) -> Option<ConstVal> {
    match (op, ins) {
        (PrimOp::Neg, &[a]) => apply_unary(UnaryOp::Neg, lookup(a)?.clone()).ok(),
        (PrimOp::Not, &[a]) => apply_unary(UnaryOp::Not, lookup(a)?.clone()).ok(),
        (PrimOp::Abs, &[a]) => eval_prelude_const("abs", std::slice::from_ref(lookup(a)?)).ok(),
        (PrimOp::And, &[a, b]) => match (lookup(a)?, lookup(b)?) {
            (ConstVal::Bool(x), ConstVal::Bool(y)) => Some(ConstVal::Bool(*x && *y)),
            _ => None,
        },
        (PrimOp::Or, &[a, b]) => match (lookup(a)?, lookup(b)?) {
            (ConstVal::Bool(x), ConstVal::Bool(y)) => Some(ConstVal::Bool(*x || *y)),
            _ => None,
        },
        (op, &[a, b]) => {
            let bin = prim_to_binop(op)?;
            let cap = max_pow_bits.min(zed_num::DEFAULT_POW_MAX_BITS);
            apply_binary(bin, lookup(a)?.clone(), lookup(b)?.clone(), cap).ok()
        }
        _ => None,
    }
}

const fn prim_to_binop(op: PrimOp) -> Option<BinOp> {
    match op {
        PrimOp::Add => Some(BinOp::Add),
        PrimOp::Sub => Some(BinOp::Sub),
        PrimOp::Mul => Some(BinOp::Mul),
        PrimOp::Div => Some(BinOp::Div),
        PrimOp::Mod => Some(BinOp::Mod),
        PrimOp::Pow => Some(BinOp::Pow),
        PrimOp::Eq => Some(BinOp::Eq),
        PrimOp::Ne => Some(BinOp::Ne),
        PrimOp::Lt => Some(BinOp::Lt),
        PrimOp::Le => Some(BinOp::Le),
        PrimOp::Gt => Some(BinOp::Gt),
        PrimOp::Ge => Some(BinOp::Ge),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use zed_num::Int;
    use zed_zir::{ConstVal, PrimOp, ValueId};

    use super::*;

    #[test]
    fn eval_ops_edge_branches_cover_min_max_ge_and_missing_zir_operands() {
        let i2 = ConstVal::Int(Int::from(2));
        let i5 = ConstVal::Int(Int::from(5));
        assert_eq!(
            eval_prelude_const("min", &[i5.clone(), i2.clone()]),
            Ok(i2.clone())
        );
        assert_eq!(
            eval_prelude_const("max", &[i2.clone(), i5.clone()]),
            Ok(i5.clone())
        );

        let v0 = ValueId(0);
        let v1 = ValueId(1);
        assert_eq!(eval_zir_prim_const(PrimOp::Neg, &[v0], |_| None, 64), None);
        assert_eq!(eval_zir_prim_const(PrimOp::Not, &[v0], |_| None, 64), None);
        assert_eq!(eval_zir_prim_const(PrimOp::Abs, &[v0], |_| None, 64), None);
        assert_eq!(
            eval_zir_prim_const(PrimOp::And, &[v0, v1], |_| None, 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(PrimOp::Or, &[v0, v1], |_| None, 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(PrimOp::Add, &[v0, v1], |_| None, 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(
                PrimOp::And,
                &[v0, v1],
                |v| Some(if v == v0 { &i5 } else { &i2 }),
                64
            ),
            None
        );
        assert_eq!(
            eval_zir_prim_const(
                PrimOp::Or,
                &[v0, v1],
                |v| Some(if v == v0 { &i5 } else { &i2 }),
                64
            ),
            None
        );
        let bt = ConstVal::Bool(true);
        assert_eq!(
            eval_zir_prim_const(PrimOp::And, &[v0, v1], |v| (v == v0).then_some(&bt), 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(PrimOp::Or, &[v0, v1], |v| (v == v0).then_some(&bt), 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(PrimOp::Add, &[v0, v1], |v| (v == v0).then_some(&i5), 64),
            None
        );
        assert_eq!(
            eval_zir_prim_const(
                PrimOp::Ge,
                &[v0, v1],
                |v| Some(if v == v0 { &i5 } else { &i2 }),
                64
            ),
            Some(ConstVal::Bool(true))
        );
    }
}
