//! Pure R1 scalar/prelude operations, IEEE 754 surface equality, `zed-kernel`
//! value conversion, BLAKE3 content-addressed PE memo cache, lexical scope
//! frames, and labeled call argument binding.

use zed_check::lit::{parse_float_lexeme, parse_int_lexeme};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, Value, eval_with_ports};
use zed_num::{CanonF32, CanonF64, Int};
use zed_resolve::DefId;
use zed_syntax::ast::{BinOp, CallArg, ExprId, UnaryOp};
use zed_types::FloatKind;
use zed_zir::{ConstVal, PrimOp, ValueId};

use crate::StageLimits;
use crate::eval_r1::{PeEvalOutcome, ResidualReason};

/// Content-addressed BLAKE3 memo table preventing duplicate PE executions.
#[derive(Clone, Debug, Default)]
pub struct PeCache {
    entries: FastHashMap<Digest, PeEvalOutcome>,
    /// Number of cache lookups satisfied without re-evaluating.
    pub hits: usize,
    /// Number of cache misses that executed evaluation.
    pub misses: usize,
}

impl PeCache {
    /// Creates an empty memo table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Computes a deterministic domain-separated BLAKE3 content key for `(expr, deps)`.
    #[must_use]
    pub fn key_for_expr(expr: ExprId, deps: &[(DefId, &ConstVal)]) -> Digest {
        let mut h = Hasher::new(Domain::Value);
        h.write_u32(expr.0);
        for (def, val) in deps {
            h.write_u32(def.0);
            hash_const_val(&mut h, val);
        }
        h.finish()
    }

    /// Looks up a cached PE outcome by content digest.
    pub fn get(&mut self, key: &Digest) -> Option<PeEvalOutcome> {
        if let Some(v) = self.entries.get(key) {
            self.hits += 1;
            Some(v.clone())
        } else {
            self.misses += 1;
            None
        }
    }

    /// Inserts a settled PE outcome into the cache.
    pub fn insert(&mut self, key: Digest, outcome: PeEvalOutcome) {
        self.entries.insert(key, outcome);
    }
}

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
        ConstVal::Bytes(b) => Value::Str(String::from_utf8_lossy(b).into_owned()),
        ConstVal::Atom(sym) => Value::atom(*sym),
    }
}

/// Evaluates a `zed-kernel` [`zed_kernel::TermId`] under [`StageLimits::work_limit`]
/// for direct differential checking against `zed-kernel`.
#[must_use]
pub fn eval_kernel_term_metered(
    arena: &zed_kernel::TermArena,
    root: zed_kernel::TermId,
    interner: &mut Interner,
    limits: StageLimits,
) -> PeEvalOutcome {
    let atoms = BuiltinAtoms::from_interner(interner);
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
        Err(zed_kernel::KernelError::OutOfFuel) => PeEvalOutcome::Residualized {
            reason: ResidualReason::WorkLimitExceeded,
        },
        Err(_) => PeEvalOutcome::Residualized {
            reason: ResidualReason::RuntimeFailure,
        },
    }
}

/// Estimates heap/word footprint of `val` in bytes for `StageLimits::mem_limit_bytes`.
#[must_use]
pub fn const_val_mem_bytes(val: &ConstVal) -> usize {
    match val {
        ConstVal::Unit
        | ConstVal::Bool(_)
        | ConstVal::F64(_)
        | ConstVal::F32(_)
        | ConstVal::Atom(_) => 16,
        ConstVal::Int(n) => 16 + n.to_string().len(),
        ConstVal::Rat(r) => 32 + r.to_string().len(),
        ConstVal::Str(s) => 24 + s.len(),
        ConstVal::Bytes(b) => 24 + b.len(),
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

/// Maps positional and labeled call arguments to formal parameter names.
pub(crate) fn bind_call_args(
    param_names: &[SymId],
    ast_args: &[CallArg],
    arg_vals: Vec<ConstVal>,
) -> Result<FastHashMap<SymId, ConstVal>, ResidualReason> {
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
    let mut frame = FastHashMap::default();
    for (&pname, slot) in param_names.iter().zip(assigned) {
        let v = slot.ok_or(ResidualReason::NonStaticOperand)?;
        frame.insert(pname, v);
    }
    Ok(frame)
}

/// IEEE 754 surface equality matching `zed-kernel` (`-0.0 == +0.0`, `NaN != NaN`).
#[must_use]
pub(crate) fn const_surface_eq(a: &ConstVal, b: &ConstVal) -> bool {
    let as_f64 = |v: &ConstVal| match v {
        ConstVal::F64(x) => Some(x.get()),
        ConstVal::F32(x) => Some(f64::from(x.get())),
        _ => None,
    };
    if let (Some(x), Some(y)) = (as_f64(a), as_f64(b)) {
        x == y
    } else {
        a == b
    }
}

pub(crate) fn eval_prelude_const(
    name: &str,
    args: &[ConstVal],
) -> Result<ConstVal, ResidualReason> {
    match (name, args) {
        ("abs", [ConstVal::Int(a)]) => Ok(ConstVal::Int(if a.is_negative() {
            a.neg()
        } else {
            a.clone()
        })),
        ("min", [ConstVal::Int(a), ConstVal::Int(b)]) => {
            Ok(ConstVal::Int(if a <= b { a.clone() } else { b.clone() }))
        }
        ("max", [ConstVal::Int(a), ConstVal::Int(b)]) => {
            Ok(ConstVal::Int(if a >= b { a.clone() } else { b.clone() }))
        }
        ("len", [ConstVal::Str(s)]) => Ok(ConstVal::Int(Int::from(s.chars().count() as u64))),
        _ => Err(ResidualReason::NonStaticOperand),
    }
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
    match (op, val) {
        (UnaryOp::Neg, ConstVal::Int(n)) => Ok(ConstVal::Int(n.neg())),
        (UnaryOp::Neg, ConstVal::F64(f)) => Ok(ConstVal::F64(CanonF64::new(-f.get()))),
        (UnaryOp::Not, ConstVal::Bool(b)) => Ok(ConstVal::Bool(!b)),
        _ => Err(ResidualReason::RuntimeFailure),
    }
}

pub(crate) fn apply_binary(
    op: BinOp,
    lhs: ConstVal,
    rhs: ConstVal,
    max_pow_bits: u64,
) -> Result<ConstVal, ResidualReason> {
    match (op, lhs, rhs) {
        (BinOp::Add, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Int(a.add(&b))),
        (BinOp::Sub, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Int(a.sub(&b))),
        (BinOp::Mul, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Int(a.mul(&b))),
        (BinOp::Div | BinOp::IntDiv, ConstVal::Int(a), ConstVal::Int(b)) => a
            .div_euclid(&b)
            .map(ConstVal::Int)
            .map_err(|_| ResidualReason::RuntimeFailure),
        (BinOp::Mod, ConstVal::Int(a), ConstVal::Int(b)) => a
            .rem_positive(&b)
            .map(ConstVal::Int)
            .map_err(|_| ResidualReason::RuntimeFailure),
        (BinOp::Pow, ConstVal::Int(a), ConstVal::Int(b)) if !b.is_negative() => a
            .pow_checked(&b, max_pow_bits)
            .map(ConstVal::Int)
            .map_err(|_| ResidualReason::MemoryLimitExceeded),
        (BinOp::Add, ConstVal::F64(a), ConstVal::F64(b)) => {
            Ok(ConstVal::F64(CanonF64::new(a.get() + b.get())))
        }
        (BinOp::Sub, ConstVal::F64(a), ConstVal::F64(b)) => {
            Ok(ConstVal::F64(CanonF64::new(a.get() - b.get())))
        }
        (BinOp::Mul, ConstVal::F64(a), ConstVal::F64(b)) => {
            Ok(ConstVal::F64(CanonF64::new(a.get() * b.get())))
        }
        (BinOp::Div, ConstVal::F64(a), ConstVal::F64(b)) => {
            Ok(ConstVal::F64(CanonF64::new(a.get() / b.get())))
        }
        (BinOp::Eq, a, b) => Ok(ConstVal::Bool(const_surface_eq(&a, &b))),
        (BinOp::Ne, a, b) => Ok(ConstVal::Bool(!const_surface_eq(&a, &b))),
        (BinOp::Lt, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Bool(a < b)),
        (BinOp::Le, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Bool(a <= b)),
        (BinOp::Gt, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Bool(a > b)),
        (BinOp::Ge, ConstVal::Int(a), ConstVal::Int(b)) => Ok(ConstVal::Bool(a >= b)),
        (BinOp::Lt, ConstVal::F64(a), ConstVal::F64(b)) => Ok(ConstVal::Bool(a.get() < b.get())),
        (BinOp::Le, ConstVal::F64(a), ConstVal::F64(b)) => Ok(ConstVal::Bool(a.get() <= b.get())),
        (BinOp::Gt, ConstVal::F64(a), ConstVal::F64(b)) => Ok(ConstVal::Bool(a.get() > b.get())),
        (BinOp::Ge, ConstVal::F64(a), ConstVal::F64(b)) => Ok(ConstVal::Bool(a.get() >= b.get())),
        (BinOp::Concat, ConstVal::Str(mut a), ConstVal::Str(b)) => {
            a.push_str(&b);
            Ok(ConstVal::Str(a))
        }
        _ => Err(ResidualReason::RuntimeFailure),
    }
}

/// Shared scalar [`PrimOp`] constant folder used by `residual.rs` so ZIR folding
/// stays 100% consistent with `eval_r1` (`div_euclid`, `rem_positive`, IEEE 754 `==`, `Pow`).
pub(crate) fn eval_zir_prim_const<'a>(
    op: PrimOp,
    ins: &[ValueId],
    lookup: impl Fn(ValueId) -> Option<&'a ConstVal>,
    max_pow_bits: u64,
) -> Option<ConstVal> {
    match (op, ins) {
        (PrimOp::Neg, &[a]) => apply_unary(UnaryOp::Neg, lookup(a)?.clone()).ok(),
        (PrimOp::Not, &[a]) => apply_unary(UnaryOp::Not, lookup(a)?.clone()).ok(),
        (PrimOp::Abs, &[a]) => eval_prelude_const("abs", &[lookup(a)?.clone()]).ok(),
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
            apply_binary(bin, lookup(a)?.clone(), lookup(b)?.clone(), max_pow_bits).ok()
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

pub(crate) fn hash_const_val(h: &mut Hasher, val: &ConstVal) {
    match val {
        ConstVal::Unit => h.write_tag(0),
        ConstVal::Bool(b) => {
            h.write_tag(1);
            h.write_bool(*b);
        }
        ConstVal::Int(n) => {
            h.write_tag(2);
            h.write_str(&n.to_string());
        }
        ConstVal::Rat(r) => {
            h.write_tag(3);
            h.write_str(&r.to_string());
        }
        ConstVal::F64(f) => {
            h.write_tag(4);
            h.write_u64(f.to_bits());
        }
        ConstVal::F32(f) => {
            h.write_tag(5);
            h.write_u32(f.to_bits());
        }
        ConstVal::Str(s) => {
            h.write_tag(6);
            h.write_str(s);
        }
        ConstVal::Bytes(b) => {
            h.write_tag(7);
            h.write_bytes(b);
        }
        ConstVal::Atom(sym) => {
            h.write_tag(8);
            h.write_u32(sym.0);
        }
    }
}
