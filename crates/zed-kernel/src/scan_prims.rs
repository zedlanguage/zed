//! Prefix-scan primitive evaluation (`scan`, `scanLeft`, `scanInclusive`,
//! `scanExclusive`) for the reference kernel (`R3-02b2`).
//!
//! Bit-identical with `zed-codegen` JIT/AOT and `zed-rt` Blelloch parallel
//! scans across empty/singleton inputs, IEEE 754-2019 float `min`/`max`
//! (`NaN` propagation and `-0.0` ordering), canonical-tree float scans,
//! affine/matrix/FSM/tupled recurrences, and failure-atom bubbling.

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalOutcome, EvalSession};
use crate::prim::eval_prim_scalar;
use crate::reduce::CanonicalTreeFold;
use crate::term::Prim;
use crate::value::{Value, merge_failure_atoms};

pub(crate) const SCAN_DIR_EXCLUSIVE: i64 = 1;
pub(crate) const SCAN_STRAT_CANONICAL_TREE: i64 = 1;
pub(crate) const SCAN_FLAG_HAS_INIT: i64 = 16;
const SCAN_FLAG_ALLOW_ATOM_ACC: i64 = 1024;

const FAST_OP_CLOSURE: i64 = 0;
const FAST_OP_INT_ADD: i64 = 1;
const FAST_OP_INT_MUL: i64 = 2;
const FAST_OP_INT_MIN: i64 = 3;
const FAST_OP_INT_MAX: i64 = 4;
const FAST_OP_INT_BIT_AND: i64 = 5;
const FAST_OP_INT_BIT_OR: i64 = 6;
const FAST_OP_INT_BIT_XOR: i64 = 7;
const FAST_OP_BOOL_AND: i64 = 8;
const FAST_OP_BOOL_OR: i64 = 9;
const FAST_OP_BOOL_XOR: i64 = 10;
const FAST_OP_F64_ADD: i64 = 11;
const FAST_OP_F64_MUL: i64 = 12;
const FAST_OP_F64_MIN: i64 = 13;
const FAST_OP_F64_MAX: i64 = 14;
const FAST_OP_STR_CONCAT: i64 = 15;

#[derive(Clone, Copy)]
struct ScanCfg {
    exclusive: bool,
    canonical_tree: bool,
    has_init: bool,
    fast_op: i64,
    allow_atom_acc: bool,
}

impl EvalSession<'_, '_> {
    /// Evaluates `Prim::PrefixScan` with operands `(coll, flags, step_fn [, init_val])`.
    pub(crate) fn eval_prefix_scan(&mut self, args: Vec<Value>) -> Result<EvalOutcome, EvalBreak> {
        let prim = Prim::PrefixScan;
        if args.len() < 3 || args.len() > 4 {
            return Err(KernelError::TypeMismatch { prim }.into());
        }
        let mut it = args.into_iter();
        let coll = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let flags_val = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let step_fn = it.next().ok_or(KernelError::TypeMismatch { prim })?;
        let init_opt = it.next();
        let flags = expect_i64(&flags_val, prim)?;
        let cfg = ScanCfg {
            exclusive: (flags & 3) == SCAN_DIR_EXCLUSIVE,
            canonical_tree: ((flags >> 2) & 3) == SCAN_STRAT_CANONICAL_TREE,
            has_init: (flags & SCAN_FLAG_HAS_INIT) != 0,
            fast_op: (flags >> 5) & 0x1F,
            allow_atom_acc: (flags & SCAN_FLAG_ALLOW_ATOM_ACC) != 0,
        };
        let init_check = if cfg.allow_atom_acc {
            None
        } else {
            init_opt.as_ref()
        };
        if let Some(atom_res) = check_scan_arg_atoms(&coll, &step_fn, init_check, self.atoms) {
            return Ok(EvalOutcome::Value(atom_res));
        }
        let elems = self.extract_ordered_elems(prim, "scan", coll)?;
        if elems.is_empty() {
            return Ok(EvalOutcome::Value(self.make_pvec(Vec::new())));
        }
        if cfg.canonical_tree {
            return self.eval_scan_canonical_tree(elems, step_fn, init_opt, cfg);
        }
        self.eval_scan_linear(elems, step_fn, init_opt, cfg)
    }

    fn eval_scan_linear(
        &mut self,
        elems: Vec<Value>,
        step_fn: Value,
        init_opt: Option<Value>,
        cfg: ScanCfg,
    ) -> Result<EvalOutcome, EvalBreak> {
        let n = elems.len();
        let mut out = Vec::with_capacity(n);
        let mut acc: Option<Value> = if cfg.has_init { init_opt } else { None };
        for (idx, elem) in elems.into_iter().enumerate() {
            if cfg.exclusive {
                if !cfg.allow_atom_acc && elem.is_atom() {
                    return Ok(EvalOutcome::Value(elem));
                }
                let cur = acc.clone().ok_or(KernelError::TypeMismatch {
                    prim: Prim::PrefixScan,
                })?;
                out.push(cur.clone());
                if idx + 1 < n {
                    let next = match self.apply_scan_step(
                        cfg.fast_op,
                        cfg.allow_atom_acc,
                        &step_fn,
                        cur,
                        elem,
                    )? {
                        EvalOutcome::Value(v) => v,
                        dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                    };
                    if !cfg.allow_atom_acc && next.is_atom() {
                        return Ok(EvalOutcome::Value(next));
                    }
                    acc = Some(next);
                }
            } else {
                let next = match acc {
                    None => {
                        if !cfg.allow_atom_acc && elem.is_atom() {
                            return Ok(EvalOutcome::Value(elem));
                        }
                        elem
                    }
                    Some(prev) => match self.apply_scan_step(
                        cfg.fast_op,
                        cfg.allow_atom_acc,
                        &step_fn,
                        prev,
                        elem,
                    )? {
                        EvalOutcome::Value(v) => v,
                        dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                    },
                };
                if !cfg.allow_atom_acc && next.is_atom() {
                    return Ok(EvalOutcome::Value(next));
                }
                out.push(next.clone());
                acc = Some(next);
            }
        }
        Ok(EvalOutcome::Value(self.make_pvec(out)))
    }

    fn eval_scan_canonical_tree(
        &mut self,
        elems: Vec<Value>,
        step_fn: Value,
        init_opt: Option<Value>,
        cfg: ScanCfg,
    ) -> Result<EvalOutcome, EvalBreak> {
        let mut out = Vec::with_capacity(elems.len());
        let mut tree = CanonicalTreeFold::new();
        let n = elems.len();
        for (idx, elem) in elems.into_iter().enumerate() {
            if !cfg.allow_atom_acc && elem.is_atom() {
                return Ok(EvalOutcome::Value(elem));
            }
            if cfg.exclusive {
                let cur = if idx == 0 {
                    init_opt.clone().ok_or(KernelError::TypeMismatch {
                        prim: Prim::PrefixScan,
                    })?
                } else {
                    match self.finish_tree_prefix(&tree, &init_opt, cfg, &step_fn)? {
                        EvalOutcome::Value(v) => v,
                        dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                    }
                };
                if !cfg.allow_atom_acc && cur.is_atom() {
                    return Ok(EvalOutcome::Value(cur));
                }
                out.push(cur);
                if idx + 1 < n
                    && let Some(dep) = self.push_tree_leaf(
                        &mut tree,
                        elem,
                        cfg.fast_op,
                        cfg.allow_atom_acc,
                        &step_fn,
                    )?
                {
                    return Ok(dep);
                }
            } else {
                if let Some(dep) =
                    self.push_tree_leaf(&mut tree, elem, cfg.fast_op, cfg.allow_atom_acc, &step_fn)?
                {
                    return Ok(dep);
                }
                let cur = match self.finish_tree_prefix(&tree, &init_opt, cfg, &step_fn)? {
                    EvalOutcome::Value(v) => v,
                    dep @ EvalOutcome::UndefinedDep { .. } => return Ok(dep),
                };
                if !cfg.allow_atom_acc && cur.is_atom() {
                    return Ok(EvalOutcome::Value(cur));
                }
                out.push(cur);
            }
        }
        Ok(EvalOutcome::Value(self.make_pvec(out)))
    }

    fn push_tree_leaf(
        &mut self,
        tree: &mut CanonicalTreeFold,
        elem: Value,
        fast_op: i64,
        allow_atom_acc: bool,
        step_fn: &Value,
    ) -> Result<Option<EvalOutcome>, EvalBreak> {
        let mut early: Option<EvalOutcome> = None;
        let res = tree.push(elem, &mut |a, b| {
            if early.is_some() {
                return Ok(Value::Unit);
            }
            match self.apply_scan_step(fast_op, allow_atom_acc, step_fn, a, b) {
                Ok(EvalOutcome::Value(v)) => {
                    if !allow_atom_acc && v.is_atom() {
                        early = Some(EvalOutcome::Value(v.clone()));
                    }
                    Ok(v)
                }
                Ok(dep @ EvalOutcome::UndefinedDep { .. }) => {
                    early = Some(dep);
                    Ok(Value::Unit)
                }
                Err(e) => Err(e),
            }
        });
        if let Some(outcome) = early {
            return Ok(Some(outcome));
        }
        res.map_err(EvalBreak::Err)?;
        Ok(None)
    }

    fn finish_tree_prefix(
        &mut self,
        tree: &CanonicalTreeFold,
        init_opt: &Option<Value>,
        cfg: ScanCfg,
        step_fn: &Value,
    ) -> Result<EvalOutcome, EvalBreak> {
        let mut early: Option<EvalOutcome> = None;
        let pref = tree
            .current_prefix(&mut |a, b| {
                if early.is_some() {
                    return Ok(Value::Unit);
                }
                match self.apply_scan_step(cfg.fast_op, cfg.allow_atom_acc, step_fn, a, b) {
                    Ok(EvalOutcome::Value(v)) => {
                        if !cfg.allow_atom_acc && v.is_atom() {
                            early = Some(EvalOutcome::Value(v.clone()));
                        }
                        Ok(v)
                    }
                    Ok(dep @ EvalOutcome::UndefinedDep { .. }) => {
                        early = Some(dep);
                        Ok(Value::Unit)
                    }
                    Err(e) => Err(e),
                }
            })
            .map_err(EvalBreak::Err)?;
        if let Some(outcome) = early {
            return Ok(outcome);
        }
        let pref_val = pref.ok_or(KernelError::TypeMismatch {
            prim: Prim::PrefixScan,
        })?;
        if cfg.has_init
            && let Some(init_v) = init_opt
        {
            return self
                .apply_scan_step(
                    cfg.fast_op,
                    cfg.allow_atom_acc,
                    step_fn,
                    init_v.clone(),
                    pref_val,
                )
                .map_err(EvalBreak::Err);
        }
        Ok(EvalOutcome::Value(pref_val))
    }

    fn apply_scan_step(
        &mut self,
        fast_op: i64,
        allow_atom_acc: bool,
        step_fn: &Value,
        lhs: Value,
        rhs: Value,
    ) -> Result<EvalOutcome, KernelError> {
        if !allow_atom_acc && lhs.is_atom() {
            return Ok(EvalOutcome::Value(lhs));
        }
        if !allow_atom_acc && rhs.is_atom() {
            return Ok(EvalOutcome::Value(rhs));
        }
        if fast_op == FAST_OP_CLOSURE {
            return self.apply_value_call(step_fn.clone(), vec![lhs, rhs]);
        }
        let res = eval_scan_fast_op(fast_op, lhs, rhs, self.atoms)?;
        Ok(EvalOutcome::Value(res))
    }
}

fn check_scan_arg_atoms(
    coll: &Value,
    step_fn: &Value,
    init_opt: Option<&Value>,
    atoms: crate::error::BuiltinAtoms,
) -> Option<Value> {
    let mut found = Vec::new();
    if coll.is_atom() {
        found.push(coll.clone());
    }
    if step_fn.is_atom() {
        found.push(step_fn.clone());
    }
    if let Some(init) = init_opt
        && init.is_atom()
    {
        found.push(init.clone());
    }
    if found.is_empty() {
        None
    } else {
        Some(merge_failure_atoms(found, atoms))
    }
}

fn eval_scan_fast_op(
    fast_op: i64,
    lhs: Value,
    rhs: Value,
    atoms: crate::error::BuiltinAtoms,
) -> Result<Value, KernelError> {
    match fast_op {
        FAST_OP_INT_ADD | FAST_OP_F64_ADD => eval_prim_scalar(Prim::Add, &[lhs, rhs], atoms),
        FAST_OP_INT_MUL | FAST_OP_F64_MUL => eval_prim_scalar(Prim::Mul, &[lhs, rhs], atoms),
        FAST_OP_INT_MIN | FAST_OP_F64_MIN => eval_prim_scalar(Prim::Min, &[lhs, rhs], atoms),
        FAST_OP_INT_MAX | FAST_OP_F64_MAX => eval_prim_scalar(Prim::Max, &[lhs, rhs], atoms),
        FAST_OP_INT_BIT_AND => eval_prim_scalar(Prim::BitAnd, &[lhs, rhs], atoms),
        FAST_OP_INT_BIT_OR => eval_prim_scalar(Prim::BitOr, &[lhs, rhs], atoms),
        FAST_OP_INT_BIT_XOR => eval_prim_scalar(Prim::BitXor, &[lhs, rhs], atoms),
        FAST_OP_BOOL_AND => eval_prim_scalar(Prim::And, &[lhs, rhs], atoms),
        FAST_OP_BOOL_OR => eval_prim_scalar(Prim::Or, &[lhs, rhs], atoms),
        FAST_OP_BOOL_XOR => match (lhs, rhs) {
            (Value::Bool(a), Value::Bool(b)) => Ok(Value::Bool(a ^ b)),
            _ => Err(KernelError::TypeMismatch {
                prim: Prim::PrefixScan,
            }),
        },
        FAST_OP_STR_CONCAT => eval_prim_scalar(Prim::Concat, &[lhs, rhs], atoms),
        _ => Err(KernelError::TypeMismatch {
            prim: Prim::PrefixScan,
        }),
    }
}

pub(crate) fn resolve_positional_bounds(
    prim: Prim,
    a1: Value,
    a2: Value,
) -> Result<(Value, Value), KernelError> {
    match (&a1, &a2) {
        (Value::Range(r), Value::Unit) => Ok(range_to_half_open_ints(r)),
        (Value::Int(_), Value::Int(_)) => Ok((a1, a2)),
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn range_to_half_open_ints(r: &crate::value::IntRange) -> (Value, Value) {
    let lo = Value::Int(r.start.clone());
    let hi = match &r.end {
        None => Value::Int(zed_num::Int::from(i64::MAX)),
        Some(end) => {
            if r.inclusive {
                Value::Int(end.add(&zed_num::Int::one()))
            } else {
                Value::Int(end.clone())
            }
        }
    };
    (lo, hi)
}

pub(crate) fn clamp_range_bounds(
    lo_val: &Value,
    hi_val: &Value,
    len: usize,
    prim: Prim,
) -> Result<(usize, usize), KernelError> {
    let (Value::Int(s), Value::Int(e)) = (lo_val, hi_val) else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let clamp = |x: &zed_num::Int| -> usize {
        if x.is_negative() {
            0
        } else {
            x.to_i64()
                .and_then(|n| usize::try_from(n).ok())
                .map_or(len, |u| u.min(len))
        }
    };
    let lo = clamp(s);
    let hi = clamp(e).max(lo);
    Ok((lo, hi))
}

pub(crate) fn expect_i64(val: &Value, prim: Prim) -> Result<i64, KernelError> {
    let Value::Int(n) = val else {
        return Err(KernelError::TypeMismatch { prim });
    };
    n.to_i64().ok_or(KernelError::TypeMismatch { prim })
}
