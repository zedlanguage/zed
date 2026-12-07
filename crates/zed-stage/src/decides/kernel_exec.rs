//! Metered `zed-kernel` execution helper for pure user-written `@decides`
//! decision procedures (`DecidesNormalizerKind::StagedKernelTerm`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, MemoryPorts, TermArena, TermId, Value, eval_with_ports,
    term_node_digest_with_interner,
};
use zed_verify::{BinOp, ProofExpr, ProofVal, UnOp};

/// Explicit `Domain::Cert` tag for canonical [`TermArena`] normalizer body digests.
pub(super) const DECIDES_KERNEL_TERM_TAG: &str = "zed.stage.decides.kernel_term.v1";

/// Computes an alpha- and interning-order-invariant canonical BLAKE3 digest over
/// `(arena, root, input_var)`, returning `None` if `root` is out of bounds.
pub(super) fn compute_kernel_term_digest(
    arena: &TermArena,
    root: TermId,
    input_var: SymId,
    interner: &Interner,
) -> Option<Digest> {
    arena.get(root)?;
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(DECIDES_KERNEL_TERM_TAG);
    h.write_str(interner.resolve(input_var).unwrap_or(""));
    let anchor = h.finish();
    Some(term_node_digest_with_interner(
        arena,
        root,
        anchor,
        Some(interner),
    ))
}

use crate::StageLimits;

use super::DecidesError;
use super::norm_chain::ReflectMeter;

/// Pre-interned AST and operator tag symbols used to losslessly encode
/// [`ProofExpr`] (including exact [`UnOp`] and [`BinOp`] discriminants) into
/// [`Value`] without mutating [`Interner`] during reflection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EncodeTags {
    val: SymId,
    var: SymId,
    un: SymId,
    bin: SymId,
    if_tag: SymId,
    tup: SymId,
    call: SymId,
    let_tag: SymId,
    un_neg: SymId,
    un_not: SymId,
    un_abs: SymId,
    bin_add: SymId,
    bin_sub: SymId,
    bin_mul: SymId,
    bin_div_euclid: SymId,
    bin_mod_euclid: SymId,
    bin_eq: SymId,
    bin_ne: SymId,
    bin_lt: SymId,
    bin_le: SymId,
    bin_gt: SymId,
    bin_ge: SymId,
    bin_and: SymId,
    bin_or: SymId,
    bin_implies: SymId,
}

impl EncodeTags {
    pub(super) fn from_interner(interner: &mut Interner) -> Self {
        Self {
            val: interner.intern("val"),
            var: interner.intern("var"),
            un: interner.intern("unary"),
            bin: interner.intern("binary"),
            if_tag: interner.intern("if"),
            tup: interner.intern("tuple"),
            call: interner.intern("call"),
            let_tag: interner.intern("let"),
            un_neg: interner.intern("un_neg"),
            un_not: interner.intern("un_not"),
            un_abs: interner.intern("un_abs"),
            bin_add: interner.intern("bin_add"),
            bin_sub: interner.intern("bin_sub"),
            bin_mul: interner.intern("bin_mul"),
            bin_div_euclid: interner.intern("bin_div_euclid"),
            bin_mod_euclid: interner.intern("bin_mod_euclid"),
            bin_eq: interner.intern("bin_eq"),
            bin_ne: interner.intern("bin_ne"),
            bin_lt: interner.intern("bin_lt"),
            bin_le: interner.intern("bin_le"),
            bin_gt: interner.intern("bin_gt"),
            bin_ge: interner.intern("bin_ge"),
            bin_and: interner.intern("bin_and"),
            bin_or: interner.intern("bin_or"),
            bin_implies: interner.intern("bin_implies"),
        }
    }

    const fn unop_sym(self, op: UnOp) -> SymId {
        match op {
            UnOp::Neg => self.un_neg,
            UnOp::Not => self.un_not,
            UnOp::Abs => self.un_abs,
        }
    }

    const fn binop_sym(self, op: BinOp) -> SymId {
        match op {
            BinOp::Add => self.bin_add,
            BinOp::Sub => self.bin_sub,
            BinOp::Mul => self.bin_mul,
            BinOp::DivEuclid => self.bin_div_euclid,
            BinOp::ModEuclid => self.bin_mod_euclid,
            BinOp::Eq => self.bin_eq,
            BinOp::Ne => self.bin_ne,
            BinOp::Lt => self.bin_lt,
            BinOp::Le => self.bin_le,
            BinOp::Gt => self.bin_gt,
            BinOp::Ge => self.bin_ge,
            BinOp::And => self.bin_and,
            BinOp::Or => self.bin_or,
            BinOp::Implies => self.bin_implies,
        }
    }
}

enum EncodeStep<'a> {
    Visit(&'a ProofExpr),
    PackTag(SymId, usize),
}

#[expect(
    clippy::too_many_arguments,
    reason = "evaluates a pure user zed-kernel normalizer strictly metered under StageLimits"
)]
pub(super) fn run_staged_kernel_decider(
    name: &str,
    arena: &TermArena,
    root: TermId,
    input_var: SymId,
    atoms: BuiltinAtoms,
    tags: EncodeTags,
    formula: &ProofExpr,
    limits: StageLimits,
    meter: &mut ReflectMeter,
) -> Result<(), DecidesError> {
    let encoded = encode_formula_to_kernel_value(formula, tags, meter)?;
    let mut env = BTreeMap::new();
    env.insert(input_var, encoded);
    let mut ports = MemoryPorts::new();
    let rem_fuel = limits.work_limit.saturating_sub(meter.work_used);
    let cfg = EvalConfig {
        fuel: Some(rem_fuel),
        ..EvalConfig::default()
    };
    match eval_with_ports(arena, root, &mut env, &mut ports, atoms, cfg) {
        Ok(Value::Bool(true)) => {
            meter.tick(1)?;
            Ok(())
        }
        Ok(Value::Bool(false)) => Err(DecidesError::NormalizerRefuted {
            name: name.to_owned(),
            detail: "staged kernel `@decides` procedure returned `false`".to_owned(),
        }),
        Ok(_) => Err(DecidesError::NormalizerRefuted {
            name: name.to_owned(),
            detail: "staged kernel `@decides` procedure did not return a `bool`".to_owned(),
        }),
        Err(zed_kernel::KernelError::OutOfFuel) => Err(DecidesError::WorkLimitExceeded {
            limit: limits.work_limit,
            used: limits.work_limit.saturating_add(1),
        }),
        Err(err) => Err(DecidesError::NormalizerRefuted {
            name: name.to_owned(),
            detail: format!("staged kernel evaluation failed closed: {err}"),
        }),
    }
}

fn encode_formula_to_kernel_value(
    expr: &ProofExpr,
    tags: EncodeTags,
    meter: &mut ReflectMeter,
) -> Result<Value, DecidesError> {
    let mut stack = vec![EncodeStep::Visit(expr)];
    let mut out: Vec<Value> = Vec::new();
    while let Some(step) = stack.pop() {
        meter.tick(1)?;
        match step {
            EncodeStep::Visit(node) => encode_visit_node(node, &tags, &mut stack, &mut out, meter)?,
            EncodeStep::PackTag(tag, len) => {
                meter.charge_bytes(len.saturating_mul(24).saturating_add(24))?;
                let start = out.len().saturating_sub(len);
                let payload = out.split_off(start);
                out.push(Value::Atom { name: tag, payload });
            }
        }
    }
    Ok(out.pop().unwrap_or(Value::Unit))
}

fn encode_visit_node<'a>(
    node: &'a ProofExpr,
    tags: &EncodeTags,
    stack: &mut Vec<EncodeStep<'a>>,
    out: &mut Vec<Value>,
    meter: &mut ReflectMeter,
) -> Result<(), DecidesError> {
    match node {
        ProofExpr::Val(v) => {
            let encoded = encode_proof_val(v, meter)?;
            meter.charge_bytes(24)?;
            out.push(Value::Atom {
                name: tags.val,
                payload: vec![encoded],
            });
        }
        ProofExpr::Var(s) => {
            meter.charge_bytes(24)?;
            out.push(Value::Atom {
                name: tags.var,
                payload: vec![Value::atom(*s)],
            });
        }
        ProofExpr::Unary { op, arg } => {
            meter.charge_bytes(24)?;
            out.push(Value::atom(tags.unop_sym(*op)));
            stack.push(EncodeStep::PackTag(tags.un, 2));
            stack.push(EncodeStep::Visit(arg));
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            meter.charge_bytes(24)?;
            out.push(Value::atom(tags.binop_sym(*op)));
            stack.push(EncodeStep::PackTag(tags.bin, 3));
            stack.push(EncodeStep::Visit(rhs));
            stack.push(EncodeStep::Visit(lhs));
        }
        ProofExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            stack.push(EncodeStep::PackTag(tags.if_tag, 3));
            stack.push(EncodeStep::Visit(else_branch));
            stack.push(EncodeStep::Visit(then_branch));
            stack.push(EncodeStep::Visit(cond));
        }
        ProofExpr::Tuple(xs) => {
            stack.push(EncodeStep::PackTag(tags.tup, xs.len()));
            for x in xs.iter().rev() {
                stack.push(EncodeStep::Visit(x));
            }
        }
        ProofExpr::Call { func, args } => {
            meter.charge_bytes(24)?;
            stack.push(EncodeStep::PackTag(tags.call, args.len() + 1));
            for a in args.iter().rev() {
                stack.push(EncodeStep::Visit(a));
            }
            out.push(Value::atom(*func));
        }
        ProofExpr::Let { name, value, body } => {
            meter.charge_bytes(24)?;
            stack.push(EncodeStep::PackTag(tags.let_tag, 3));
            stack.push(EncodeStep::Visit(body));
            stack.push(EncodeStep::Visit(value));
            out.push(Value::atom(*name));
        }
    }
    Ok(())
}

fn encode_proof_val(val: &ProofVal, meter: &mut ReflectMeter) -> Result<Value, DecidesError> {
    enum Step<'a> {
        Visit(&'a ProofVal),
        PackTuple(usize),
    }
    let mut stack = vec![Step::Visit(val)];
    let mut out = Vec::new();
    while let Some(step) = stack.pop() {
        meter.tick(1)?;
        match step {
            Step::Visit(ProofVal::Bool(b)) => {
                meter.charge_bytes(24)?;
                out.push(Value::Bool(*b));
            }
            Step::Visit(ProofVal::Int(n)) => {
                meter.charge_bytes(24)?;
                out.push(Value::Int(n.clone()));
            }
            Step::Visit(ProofVal::Atom(a)) => {
                meter.charge_bytes(24)?;
                out.push(Value::atom(*a));
            }
            Step::Visit(ProofVal::Tuple(xs)) => {
                stack.push(Step::PackTuple(xs.len()));
                for x in xs.iter().rev() {
                    stack.push(Step::Visit(x));
                }
            }
            Step::PackTuple(len) => {
                meter.charge_bytes(len.saturating_mul(24).saturating_add(24))?;
                let start = out.len().saturating_sub(len);
                let elems = out.split_off(start);
                out.push(Value::Tuple(elems));
            }
        }
    }
    Ok(out.pop().unwrap_or(Value::Unit))
}
