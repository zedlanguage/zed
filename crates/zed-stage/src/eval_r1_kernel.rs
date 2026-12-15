//! `zed-kernel`-backed metered primitive and prelude evaluator for R1 partial
//! evaluation (`R1-07c/r1-pe-eval`).
//!
//! Replaces duplicated Rust scalar/prelude arithmetic with direct delegation
//! through [`eval_kernel_term_metered_with_atoms`] (`zed_kernel::eval_with_ports`)
//! governed strictly by [`StageLimits`] `(W, M)` and Figueroa-exact `f32`
//! single-rounding via `Prim::CastToF32` (`design/03-02 §2.4`).

#![forbid(unsafe_code)]

use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, KernelError, MemoryPorts, Prim, Term, TermArena, TermId, Value,
    eval_with_ports,
};
use zed_num::{CanonF32, Int};
use zed_syntax::ast::{BinOp, UnaryOp};
use zed_zir::ConstVal;

use crate::StageLimits;
use crate::eval_ops::{const_to_kernel_value, const_val_mem_bytes, kernel_value_to_const};
use crate::eval_r1::{PeEvalOutcome, ResidualReason};

const SYNTH_ATOM_BASE: u32 = 0xFFFF_FF00;

/// Constructs a [`BuiltinAtoms`] table from a shared `&Interner` without
/// mutating it, assigning disjoint high sentinel IDs for uninterned built-ins.
#[must_use]
pub(crate) fn builtin_atoms_from_ref(interner: &Interner) -> BuiltinAtoms {
    let get = |name: &str, off: u32| interner.get(name).unwrap_or(SymId(SYNTH_ATOM_BASE + off));
    BuiltinAtoms {
        div_by_zero: get("divByZero", 0),
        out_of_bounds: get("outOfBounds", 1),
        not_found: get("notFound", 2),
        empty: get("empty", 3),
        none: get("none", 4),
        errs: get("errs", 5),
        boundary: get("boundary", 6),
        invalid: get("invalid", 7),
        ok: get("ok", 8),
        full: get("full", 9),
        io_error: get("ioError", 10),
        collision: get("collision", 11),
        assert_empty: get("assertEmpty", 12),
        left: get("left", 13),
        right: get("right", 14),
        removed: get("removed", 15),
        changed: get("changed", 16),
        added: get("added", 17),
        bad_encoding: get("badEncoding", 18),
        not_finite: get("notFinite", 19),
    }
}

/// Constructs a synthetic [`BuiltinAtoms`] table for interner-free constant folds.
#[must_use]
pub(crate) const fn synthetic_builtin_atoms() -> BuiltinAtoms {
    BuiltinAtoms {
        div_by_zero: SymId(SYNTH_ATOM_BASE),
        out_of_bounds: SymId(SYNTH_ATOM_BASE + 1),
        not_found: SymId(SYNTH_ATOM_BASE + 2),
        empty: SymId(SYNTH_ATOM_BASE + 3),
        none: SymId(SYNTH_ATOM_BASE + 4),
        errs: SymId(SYNTH_ATOM_BASE + 5),
        boundary: SymId(SYNTH_ATOM_BASE + 6),
        invalid: SymId(SYNTH_ATOM_BASE + 7),
        ok: SymId(SYNTH_ATOM_BASE + 8),
        full: SymId(SYNTH_ATOM_BASE + 9),
        io_error: SymId(SYNTH_ATOM_BASE + 10),
        collision: SymId(SYNTH_ATOM_BASE + 11),
        assert_empty: SymId(SYNTH_ATOM_BASE + 12),
        left: SymId(SYNTH_ATOM_BASE + 13),
        right: SymId(SYNTH_ATOM_BASE + 14),
        removed: SymId(SYNTH_ATOM_BASE + 15),
        changed: SymId(SYNTH_ATOM_BASE + 16),
        added: SymId(SYNTH_ATOM_BASE + 17),
        bad_encoding: SymId(SYNTH_ATOM_BASE + 18),
        not_finite: SymId(SYNTH_ATOM_BASE + 19),
    }
}

/// Core metered `zed-kernel` evaluator shared by [`crate::eval_kernel_term_metered`]
/// and all kernel-backed R1 PE primitive / prelude evaluations.
#[must_use]
pub(crate) fn eval_kernel_term_metered_with_atoms(
    arena: &TermArena,
    root: TermId,
    atoms: BuiltinAtoms,
    limits: StageLimits,
) -> PeEvalOutcome {
    let mut env = std::collections::BTreeMap::new();
    let mut ports = MemoryPorts::new();
    let cfg = EvalConfig {
        fuel: Some(limits.work_limit),
        ..EvalConfig::default()
    };
    match eval_with_ports(arena, root, &mut env, &mut ports, atoms, cfg) {
        Ok(val) => match kernel_value_to_const(&val) {
            Some(c) if const_val_mem_bytes(&c) <= limits.mem_limit_bytes => {
                PeEvalOutcome::Evaluated(c)
            }
            Some(_) => PeEvalOutcome::Residualized {
                reason: ResidualReason::MemoryLimitExceeded,
            },
            None => PeEvalOutcome::Residualized {
                reason: ResidualReason::RuntimeFailure,
            },
        },
        Err(KernelError::OutOfFuel) => PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded,
        },
        Err(KernelError::ExponentOverflow) => PeEvalOutcome::Residualized {
            reason: ResidualReason::MemoryLimitExceeded,
        },
        Err(_) => PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure,
        },
    }
}

fn outcome_to_result(out: PeEvalOutcome) -> Result<ConstVal, ResidualReason> {
    match out {
        PeEvalOutcome::Evaluated(c) => Ok(c),
        PeEvalOutcome::Residualized { reason } => Err(reason),
    }
}

fn run_kernel_prim(
    prim: Prim,
    args: &[ConstVal],
    atoms: BuiltinAtoms,
    limits: StageLimits,
    wrap_f32: bool,
) -> Result<ConstVal, ResidualReason> {
    let mut arena = TermArena::new();
    let arg_terms: Vec<TermId> = args
        .iter()
        .map(|v| arena.alloc(Term::Lit(const_to_kernel_value(v))))
        .collect();
    let prim_t = arena.alloc(Term::Prim {
        prim,
        args: arg_terms,
    });
    let root = if wrap_f32 {
        arena.alloc(Term::Prim {
            prim: Prim::CastToF32,
            args: vec![prim_t],
        })
    } else {
        prim_t
    };
    let res = outcome_to_result(eval_kernel_term_metered_with_atoms(
        &arena, root, atoms, limits,
    ))?;
    if matches!(res, ConstVal::Atom(sym) if is_runtime_failure_atom(sym, atoms)) {
        return Err(ResidualReason::RuntimeFailure);
    }
    if wrap_f32 {
        match res {
            ConstVal::F64(f) => Ok(ConstVal::F32(CanonF32::new(f.get() as f32))),
            other => Ok(other),
        }
    } else {
        Ok(res)
    }
}

fn is_runtime_failure_atom(sym: SymId, atoms: BuiltinAtoms) -> bool {
    sym.0 >= SYNTH_ATOM_BASE
        || sym == atoms.div_by_zero
        || sym == atoms.out_of_bounds
        || sym == atoms.invalid
        || sym == atoms.bad_encoding
        || sym == atoms.not_finite
}

/// Evaluates surface equality via `zed-kernel`'s [`Prim::Eq`].
#[must_use]
pub(crate) fn eval_surface_eq_kernel(a: &ConstVal, b: &ConstVal) -> bool {
    matches!(
        run_kernel_prim(
            Prim::Eq,
            &[a.clone(), b.clone()],
            synthetic_builtin_atoms(),
            StageLimits::default(),
            false,
        ),
        Ok(ConstVal::Bool(true))
    )
}

/// Evaluates unary R1 operators (`-`, `!`) via metered `zed-kernel`.
pub(crate) fn eval_unary_metered(
    op: UnaryOp,
    val: ConstVal,
    atoms: BuiltinAtoms,
    limits: StageLimits,
) -> Result<ConstVal, ResidualReason> {
    let (prim, is_f32) = match (op, &val) {
        (UnaryOp::Neg, ConstVal::Int(_) | ConstVal::Rat(_) | ConstVal::F64(_)) => {
            (Prim::Neg, false)
        }
        (UnaryOp::Neg, ConstVal::F32(_)) => (Prim::Neg, true),
        (UnaryOp::Not, ConstVal::Bool(_)) => (Prim::Not, false),
        _ => return Err(ResidualReason::RuntimeFailure),
    };
    run_kernel_prim(prim, &[val], atoms, limits, is_f32)
}

/// Evaluates binary R1 operators via metered `zed-kernel` with Figueroa-exact
/// `f32` arithmetic and explicit `Pow` bit-budget checking.
pub(crate) fn eval_binary_metered(
    op: BinOp,
    lhs: ConstVal,
    rhs: ConstVal,
    atoms: BuiltinAtoms,
    limits: StageLimits,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    if matches!(op, BinOp::Eq | BinOp::Ne) {
        let prim = if op == BinOp::Eq { Prim::Eq } else { Prim::Ne };
        return run_kernel_prim(prim, &[lhs, rhs], atoms, limits, false);
    }
    if op == BinOp::Pow {
        return eval_pow_metered(&lhs, &rhs, atoms, limits, max_pow_bits);
    }
    if int_arith_exceeds_bit_budget(op, &lhs, &rhs, max_pow_bits) {
        return Err(ResidualReason::MemoryLimitExceeded);
    }
    let (prim, wrap_f32, check_div0) = classify_binary_kernel_prim(op, &lhs, &rhs)?;
    let out = run_kernel_prim(prim, &[lhs, rhs], atoms, limits, wrap_f32)?;
    if check_div0 && matches!(out, ConstVal::Atom(s) if s == atoms.div_by_zero) {
        return Err(ResidualReason::RuntimeFailure);
    }
    Ok(out)
}

fn eval_pow_metered(
    lhs: &ConstVal,
    rhs: &ConstVal,
    atoms: BuiltinAtoms,
    limits: StageLimits,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    let (ConstVal::Int(base), ConstVal::Int(exp)) = (lhs, rhs) else {
        return Err(ResidualReason::RuntimeFailure);
    };
    if exp.is_negative() {
        return Err(ResidualReason::RuntimeFailure);
    }
    if pow_exceeds_bit_budget(base, exp, max_pow_bits) {
        return Err(ResidualReason::MemoryLimitExceeded);
    }
    run_kernel_prim(Prim::Pow, &[lhs.clone(), rhs.clone()], atoms, limits, false)
}

pub(crate) fn int_arith_exceeds_bit_budget(
    op: BinOp,
    lhs: &ConstVal,
    rhs: &ConstVal,
    max_bits: u64,
) -> bool {
    let (ConstVal::Int(a), ConstVal::Int(b)) = (lhs, rhs) else {
        return false;
    };
    match op {
        BinOp::Mul => {
            !a.is_zero() && !b.is_zero() && a.bit_len().saturating_add(b.bit_len()) > max_bits
        }
        BinOp::Add | BinOp::Sub => a.bit_len().max(b.bit_len()).saturating_add(1) > max_bits,
        _ => false,
    }
}

fn pow_exceeds_bit_budget(base: &Int, exp: &Int, max_bits: u64) -> bool {
    if exp.is_zero() || base.is_zero() || *base == Int::one() || *base == Int::from(-1) {
        return false;
    }
    let Some(exp_u64) = exp.to_u64() else {
        return true;
    };
    let min_bits_per_step = base.bit_len().saturating_sub(1).max(1);
    min_bits_per_step.saturating_mul(exp_u64) > max_bits
}

fn classify_binary_kernel_prim(
    op: BinOp,
    lhs: &ConstVal,
    rhs: &ConstVal,
) -> Result<(Prim, bool, bool), ResidualReason> {
    let f32_pair = matches!((lhs, rhs), (ConstVal::F32(_), ConstVal::F32(_)));
    let f64_pair = matches!((lhs, rhs), (ConstVal::F64(_), ConstVal::F64(_)));
    let rat_pair = matches!((lhs, rhs), (ConstVal::Rat(_), ConstVal::Rat(_)));
    let int_pair = matches!((lhs, rhs), (ConstVal::Int(_), ConstVal::Int(_)));
    let str_pair = matches!((lhs, rhs), (ConstVal::Str(_), ConstVal::Str(_)));

    match op {
        BinOp::Add if str_pair => Ok((Prim::Concat, false, false)),
        BinOp::Concat if str_pair => Ok((Prim::Concat, false, false)),
        BinOp::Add if int_pair || rat_pair || f64_pair || f32_pair => {
            Ok((Prim::Add, f32_pair, false))
        }
        BinOp::Sub if int_pair || rat_pair || f64_pair || f32_pair => {
            Ok((Prim::Sub, f32_pair, false))
        }
        BinOp::Mul if int_pair || rat_pair || f64_pair || f32_pair => {
            Ok((Prim::Mul, f32_pair, false))
        }
        BinOp::Div if int_pair => Ok((Prim::Div, false, true)),
        BinOp::IntDiv if int_pair => Ok((Prim::Div, false, true)),
        BinOp::Div if rat_pair => Ok((Prim::FDiv, false, true)),
        BinOp::Div if f64_pair || f32_pair => Ok((Prim::FDiv, f32_pair, false)),
        BinOp::Mod if int_pair => Ok((Prim::Mod, false, true)),
        BinOp::Lt if int_pair || rat_pair || f64_pair || f32_pair => Ok((Prim::Lt, false, false)),
        BinOp::Le if int_pair || rat_pair || f64_pair || f32_pair => Ok((Prim::Le, false, false)),
        BinOp::Gt if int_pair || rat_pair || f64_pair || f32_pair => Ok((Prim::Gt, false, false)),
        BinOp::Ge if int_pair || rat_pair || f64_pair || f32_pair => Ok((Prim::Ge, false, false)),
        _ => Err(ResidualReason::RuntimeFailure),
    }
}

/// Evaluates pure R1 prelude functions (`abs`, `min`, `max`, `len`, `Utf8String`,
/// `int`, `f64`, `f32`, `show`, `bitAnd`, `bitOr`, `bitXor`, `bitNot`, `shl`,
/// `shr`, `from_codepoint`, `str_from_bytes`) via metered `zed-kernel`.
pub(crate) fn eval_prelude_metered(
    name: &str,
    args: &[ConstVal],
    interner: Option<&Interner>,
    atoms: BuiltinAtoms,
    limits: StageLimits,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    match (name, args) {
        ("abs", [ConstVal::Int(_)]) => run_kernel_prim(Prim::Abs, args, atoms, limits, false),
        ("min", [ConstVal::Int(_), ConstVal::Int(_)] | [ConstVal::F64(_), ConstVal::F64(_)]) => {
            run_kernel_prim(Prim::Min, args, atoms, limits, false)
        }
        ("max", [ConstVal::Int(_), ConstVal::Int(_)] | [ConstVal::F64(_), ConstVal::F64(_)]) => {
            run_kernel_prim(Prim::Max, args, atoms, limits, false)
        }
        ("len", [ConstVal::Str(_)]) => run_kernel_prim(Prim::StrLen, args, atoms, limits, false),
        ("bitAnd", [ConstVal::Int(_), ConstVal::Int(_)]) => {
            run_kernel_prim(Prim::BitAnd, args, atoms, limits, false)
        }
        ("bitOr", [ConstVal::Int(_), ConstVal::Int(_)]) => {
            run_kernel_prim(Prim::BitOr, args, atoms, limits, false)
        }
        ("bitXor", [ConstVal::Int(_), ConstVal::Int(_)]) => {
            run_kernel_prim(Prim::BitXor, args, atoms, limits, false)
        }
        ("bitNot", [ConstVal::Int(_)]) => run_kernel_prim(Prim::BitNot, args, atoms, limits, false),
        ("shl" | "shr", [ConstVal::Int(a), ConstVal::Int(b)]) if !b.is_negative() => {
            eval_shift_metered(name == "shl", a, b, atoms, limits, max_pow_bits)
        }
        ("from_codepoint", [ConstVal::Int(_)]) => {
            run_kernel_prim(Prim::StrFromCodepoint, args, atoms, limits, false)
        }
        ("str_from_bytes", [ConstVal::Bytes(_)]) => {
            run_kernel_prim(Prim::StrFromBytes, args, atoms, limits, false)
        }
        ("int", [ConstVal::Int(_) | ConstVal::F64(_) | ConstVal::F32(_) | ConstVal::Rat(_)]) => {
            run_kernel_prim(Prim::CastToInt, args, atoms, limits, false)
        }
        ("f64", [ConstVal::Int(_) | ConstVal::F64(_) | ConstVal::F32(_) | ConstVal::Rat(_)]) => {
            run_kernel_prim(Prim::CastToF64, args, atoms, limits, false)
        }
        ("f32", [ConstVal::Int(_) | ConstVal::F64(_) | ConstVal::F32(_) | ConstVal::Rat(_)]) => {
            run_kernel_prim(Prim::CastToF32, args, atoms, limits, true)
        }
        ("Utf8String", [ConstVal::F32(_)]) => {
            run_kernel_prim(Prim::CastF32ToStr, args, atoms, limits, false)
        }
        (
            "Utf8String",
            [
                ConstVal::Str(_)
                | ConstVal::Int(_)
                | ConstVal::Bool(_)
                | ConstVal::F64(_)
                | ConstVal::Rat(_),
            ],
        ) => run_kernel_prim(Prim::CastToStr, args, atoms, limits, false),
        ("show", [x]) => eval_show_const_metered(x, interner, atoms, limits),
        _ => Err(ResidualReason::NonStaticOperand),
    }
}

fn eval_show_const_metered(
    val: &ConstVal,
    interner: Option<&Interner>,
    atoms: BuiltinAtoms,
    limits: StageLimits,
) -> Result<ConstVal, ResidualReason> {
    match val {
        ConstVal::Unit => Ok(ConstVal::Str("()".to_owned())),
        ConstVal::Atom(sym) => {
            let name = interner.and_then(|i| i.resolve(*sym)).unwrap_or("atom");
            Ok(ConstVal::Str(format!("#{name}")))
        }
        ConstVal::F32(_) => run_kernel_prim(
            Prim::CastF32ToStr,
            std::slice::from_ref(val),
            atoms,
            limits,
            false,
        ),
        ConstVal::Str(_)
        | ConstVal::Int(_)
        | ConstVal::Bool(_)
        | ConstVal::F64(_)
        | ConstVal::Rat(_) => run_kernel_prim(
            Prim::CastToStr,
            std::slice::from_ref(val),
            atoms,
            limits,
            false,
        ),
        ConstVal::Bytes(_) => Err(ResidualReason::NonStaticOperand),
    }
}

fn eval_shift_metered(
    is_shl: bool,
    a: &Int,
    b: &Int,
    atoms: BuiltinAtoms,
    limits: StageLimits,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    if is_shl && a.is_zero() {
        return Ok(ConstVal::Int(Int::zero()));
    }
    let two = Int::from(2);
    if pow_exceeds_bit_budget(&two, b, max_pow_bits) {
        if !is_shl && b.to_u64().is_none_or(|sh| sh >= a.bit_len()) {
            return Ok(ConstVal::Int(if a.is_negative() {
                Int::from(-1)
            } else {
                Int::zero()
            }));
        }
        return Err(ResidualReason::MemoryLimitExceeded);
    }
    let mut arena = TermArena::new();
    let ta = arena.alloc(Term::Lit(Value::Int(a.clone())));
    let t2 = arena.alloc(Term::Lit(Value::Int(two)));
    let tb = arena.alloc(Term::Lit(Value::Int(b.clone())));
    let pow2 = arena.alloc(Term::Prim {
        prim: Prim::Pow,
        args: vec![t2, tb],
    });
    let op = if is_shl { Prim::Mul } else { Prim::Div };
    let root = arena.alloc(Term::Prim {
        prim: op,
        args: vec![ta, pow2],
    });
    outcome_to_result(eval_kernel_term_metered_with_atoms(
        &arena, root, atoms, limits,
    ))
}

#[cfg(test)]
mod budget_tests {
    use super::*;

    #[test]
    fn int_arith_bit_budget_handles_zero_mul_and_add_sub_caps() {
        let zero = ConstVal::Int(Int::zero());
        let mut b = Int::from(2);
        for _ in 0..15 {
            b = b.mul(&b);
        }
        let big = ConstVal::Int(b);
        let two = ConstVal::Int(Int::from(2));
        assert!(!int_arith_exceeds_bit_budget(
            BinOp::Mul,
            &zero,
            &big,
            65_536
        ));
        assert!(int_arith_exceeds_bit_budget(BinOp::Mul, &big, &big, 65_536));
        assert!(int_arith_exceeds_bit_budget(BinOp::Add, &big, &big, 32_768));
        assert!(int_arith_exceeds_bit_budget(
            BinOp::Sub,
            &big,
            &zero,
            32_768
        ));
        assert!(!int_arith_exceeds_bit_budget(BinOp::Add, &two, &two, 64));
        assert!(!int_arith_exceeds_bit_budget(BinOp::Eq, &big, &big, 8));
    }
}
