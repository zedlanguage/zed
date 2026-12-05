//! Exact affine extraction and hypothesis/goal binding for [`ProofTerm::Domain`],
//! [`ProofTerm::Cases`], and [`ProofTerm::Induction`].
//!
//! Ensures that every linear premise cited by `#domain` is genuinely entailed by
//! an active hypothesis in scope, and that the linear goal matches the current
//! goal proposition—preventing forged dummy contradictions.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;

use crate::farkas::verify_farkas;
use crate::linear::{LinearCert, LinearIneq, LinearProblem, LinearTerm, VarDomain};
use crate::proof_kernel::{BinOp, ProofError, ProofExpr, ProofVal, UnOp};

/// Verifies a `#domain` proof step by binding `problem.premises` strictly to
/// active hypotheses and `problem.goal` strictly to `goal`, then replaying
/// `cert` through [`verify_farkas`].
pub(crate) fn verify_domain_step(
    var_map: &[SymId],
    problem: &LinearProblem,
    cert: &LinearCert,
    hyps: &[ProofExpr],
    goal: &ProofExpr,
) -> Result<(), ProofError> {
    if var_map.len() != problem.domains.len() {
        return Err(ProofError::DomainInvalidVarMap);
    }
    let mut var_to_idx: FastHashMap<SymId, u32> =
        FastHashMap::with_capacity_and_hasher(var_map.len(), Default::default());
    for (idx, (&sym, &dom)) in var_map.iter().zip(problem.domains.iter()).enumerate() {
        if dom != VarDomain::Int || var_to_idx.insert(sym, idx as u32).is_some() {
            return Err(ProofError::DomainInvalidVarMap);
        }
    }

    let mut hyp_rows: FastHashSet<LinearIneq> = FastHashSet::default();
    for hyp in hyps {
        collect_hyp_linear_rows(hyp, &var_to_idx, &mut hyp_rows);
    }
    for (index, premise) in problem.premises.iter().enumerate() {
        if !hyp_rows.contains(premise) {
            return Err(ProofError::DomainUnboundPremise { index });
        }
    }

    if let Some(goal_row) = &problem.goal {
        let Some(expected) = prop_to_single_ineq(goal, &var_to_idx) else {
            return Err(ProofError::DomainGoalMismatch);
        };
        if &expected != goal_row {
            return Err(ProofError::DomainGoalMismatch);
        }
    }

    let _conclusion = verify_farkas(problem, cert)?;
    Ok(())
}

/// Checks whether active hypotheses justify `lo <= on` and `on <= hi`.
pub(crate) fn hyps_justify_int_range(
    hyps: &[ProofExpr],
    on: &ProofExpr,
    lo: &Int,
    hi: &Int,
) -> bool {
    let mut has_lo = false;
    let mut has_hi = false;
    let mut work: Vec<&ProofExpr> = hyps.iter().collect();
    while let Some(expr) = work.pop() {
        if let ProofExpr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } = expr
        {
            work.push(rhs);
            work.push(lhs);
            continue;
        }
        if matches_lower_bound(expr, on, lo) {
            has_lo = true;
        }
        if matches_upper_bound(expr, on, hi) {
            has_hi = true;
        }
        if has_lo && has_hi {
            return true;
        }
    }
    false
}

/// Checks whether active hypotheses contain a disjunction covering `(on == v)`
/// whose members are all contained within `allowed_vals`.
pub(crate) fn hyps_justify_finite_vals(
    hyps: &[ProofExpr],
    on: &ProofExpr,
    allowed_vals: &FastHashSet<ProofVal>,
) -> bool {
    let mut work: Vec<&ProofExpr> = hyps.iter().collect();
    while let Some(expr) = work.pop() {
        if let ProofExpr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } = expr
        {
            work.push(rhs);
            work.push(lhs);
            continue;
        }
        if is_val_membership_disjunction(expr, on, allowed_vals) {
            return true;
        }
    }
    false
}

/// Checks whether active hypotheses contain a disjunction covering `(on == a)`
/// whose members are all contained within `allowed_atoms`.
pub(crate) fn hyps_justify_finite_atoms(
    hyps: &[ProofExpr],
    on: &ProofExpr,
    allowed_atoms: &FastHashSet<SymId>,
) -> bool {
    let mut allowed_vals: FastHashSet<ProofVal> =
        FastHashSet::with_capacity_and_hasher(allowed_atoms.len(), Default::default());
    for &atom in allowed_atoms {
        allowed_vals.insert(ProofVal::Atom(atom));
    }
    hyps_justify_finite_vals(hyps, on, &allowed_vals)
}

/// Returns `true` when `expr` expresses the non-negativity guard `on >= 0` or `0 <= on`.
pub(crate) fn is_nonneg_guard(expr: &ProofExpr, on: SymId) -> bool {
    let var = ProofExpr::Var(on);
    let zero = Int::zero();
    matches_lower_bound(expr, &var, &zero)
}

fn matches_lower_bound(expr: &ProofExpr, target: &ProofExpr, lo: &Int) -> bool {
    match expr {
        ProofExpr::Binary {
            op: BinOp::Ge,
            lhs,
            rhs,
        } => lhs.as_ref() == target && matches_int_const(rhs, lo),
        ProofExpr::Binary {
            op: BinOp::Le,
            lhs,
            rhs,
        } => rhs.as_ref() == target && matches_int_const(lhs, lo),
        _ => false,
    }
}

fn matches_upper_bound(expr: &ProofExpr, target: &ProofExpr, hi: &Int) -> bool {
    match expr {
        ProofExpr::Binary {
            op: BinOp::Le,
            lhs,
            rhs,
        } => lhs.as_ref() == target && matches_int_const(rhs, hi),
        ProofExpr::Binary {
            op: BinOp::Ge,
            lhs,
            rhs,
        } => rhs.as_ref() == target && matches_int_const(lhs, hi),
        _ => false,
    }
}

fn matches_int_const(expr: &ProofExpr, expected: &Int) -> bool {
    matches!(expr, ProofExpr::Val(ProofVal::Int(n)) if n == expected)
}

fn is_val_membership_disjunction(
    expr: &ProofExpr,
    on: &ProofExpr,
    allowed_vals: &FastHashSet<ProofVal>,
) -> bool {
    let mut disjuncts = vec![expr];
    let mut saw_any = false;
    while let Some(node) = disjuncts.pop() {
        match node {
            ProofExpr::Binary {
                op: BinOp::Or,
                lhs,
                rhs,
            } => {
                disjuncts.push(rhs);
                disjuncts.push(lhs);
            }
            ProofExpr::Binary {
                op: BinOp::Eq,
                lhs,
                rhs,
            } => {
                let val = if lhs.as_ref() == on {
                    extract_val(rhs)
                } else if rhs.as_ref() == on {
                    extract_val(lhs)
                } else {
                    None
                };
                match val {
                    Some(v) if allowed_vals.contains(v) => saw_any = true,
                    _ => return false,
                }
            }
            _ => return false,
        }
    }
    saw_any
}

const fn extract_val(expr: &ProofExpr) -> Option<&ProofVal> {
    match expr {
        ProofExpr::Val(v) => Some(v),
        _ => None,
    }
}

fn collect_hyp_linear_rows(
    hyp: &ProofExpr,
    var_to_idx: &FastHashMap<SymId, u32>,
    out: &mut FastHashSet<LinearIneq>,
) {
    let mut stack = vec![hyp];
    while let Some(node) = stack.pop() {
        if let ProofExpr::Binary {
            op: BinOp::And,
            lhs,
            rhs,
        } = node
        {
            stack.push(rhs);
            stack.push(lhs);
            continue;
        }
        if let Some(rows) = prop_to_linear_rows(node, var_to_idx) {
            for row in rows {
                out.insert(row);
            }
        }
    }
}

fn prop_to_single_ineq(
    prop: &ProofExpr,
    var_to_idx: &FastHashMap<SymId, u32>,
) -> Option<LinearIneq> {
    let rows = prop_to_linear_rows(prop, var_to_idx)?;
    if rows.len() == 1 {
        rows.into_iter().next()
    } else {
        None
    }
}

fn prop_to_linear_rows(
    prop: &ProofExpr,
    var_to_idx: &FastHashMap<SymId, u32>,
) -> Option<Vec<LinearIneq>> {
    match prop {
        ProofExpr::Unary { op: UnOp::Not, arg } => {
            negated_prop_to_row(arg, var_to_idx).map(|r| vec![r])
        }
        ProofExpr::Binary { op, lhs, rhs } => {
            let a = extract_affine(lhs, var_to_idx)?;
            let b = extract_affine(rhs, var_to_idx)?;
            let diff = a.sub(&b);
            match op {
                BinOp::Le => Some(vec![diff.into_le_zero()]),
                BinOp::Lt => Some(vec![diff.into_lt_zero()]),
                BinOp::Ge => Some(vec![diff.neg().into_le_zero()]),
                BinOp::Gt => Some(vec![diff.neg().into_lt_zero()]),
                BinOp::Eq => Some(vec![diff.clone().into_le_zero(), diff.neg().into_le_zero()]),
                _ => None,
            }
        }
        _ => None,
    }
}

fn negated_prop_to_row(
    inner: &ProofExpr,
    var_to_idx: &FastHashMap<SymId, u32>,
) -> Option<LinearIneq> {
    let ProofExpr::Binary { op, lhs, rhs } = inner else {
        return None;
    };
    let a = extract_affine(lhs, var_to_idx)?;
    let b = extract_affine(rhs, var_to_idx)?;
    let diff = a.sub(&b);
    match op {
        BinOp::Le => Some(diff.neg().into_lt_zero()),
        BinOp::Lt => Some(diff.neg().into_le_zero()),
        BinOp::Ge => Some(diff.into_lt_zero()),
        BinOp::Gt => Some(diff.into_le_zero()),
        _ => None,
    }
}

#[derive(Clone, Debug)]
struct AffineForm {
    coeffs: FastHashMap<u32, Int>,
    constant: Int,
}

impl AffineForm {
    fn constant(c: Int) -> Self {
        Self {
            coeffs: FastHashMap::default(),
            constant: c,
        }
    }

    fn var(idx: u32) -> Self {
        let mut coeffs = FastHashMap::default();
        coeffs.insert(idx, Int::one());
        Self {
            coeffs,
            constant: Int::zero(),
        }
    }

    fn is_constant(&self) -> bool {
        self.coeffs.is_empty()
    }

    fn neg(&self) -> Self {
        let mut coeffs =
            FastHashMap::with_capacity_and_hasher(self.coeffs.len(), Default::default());
        for (&v, c) in &self.coeffs {
            coeffs.insert(v, c.neg());
        }
        Self {
            coeffs,
            constant: self.constant.neg(),
        }
    }

    fn scale(&self, factor: &Int) -> Self {
        if factor.is_zero() {
            return Self::constant(Int::zero());
        }
        let mut coeffs =
            FastHashMap::with_capacity_and_hasher(self.coeffs.len(), Default::default());
        for (&v, c) in &self.coeffs {
            let scaled = c.mul(factor);
            if !scaled.is_zero() {
                coeffs.insert(v, scaled);
            }
        }
        Self {
            coeffs,
            constant: self.constant.mul(factor),
        }
    }

    fn add(&self, other: &Self) -> Self {
        let mut coeffs = self.coeffs.clone();
        for (&v, c) in &other.coeffs {
            let next = match coeffs.get(&v) {
                Some(prev) => prev.add(c),
                None => c.clone(),
            };
            if next.is_zero() {
                coeffs.remove(&v);
            } else {
                coeffs.insert(v, next);
            }
        }
        Self {
            coeffs,
            constant: self.constant.add(&other.constant),
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    fn into_le_zero(self) -> LinearIneq {
        let mut pairs: Vec<(u32, Int)> = self.coeffs.into_iter().collect();
        pairs.sort_unstable_by_key(|(v, _)| *v);
        let terms = pairs
            .into_iter()
            .map(|(var, coeff)| LinearTerm { var, coeff })
            .collect();
        LinearIneq {
            terms,
            bound: self.constant.neg(),
        }
    }

    fn into_lt_zero(self) -> LinearIneq {
        let mut row = self.into_le_zero();
        row.bound = row.bound.sub(&Int::one());
        row
    }
}

fn extract_affine(expr: &ProofExpr, var_to_idx: &FastHashMap<SymId, u32>) -> Option<AffineForm> {
    enum AffineOp {
        Add,
        Sub,
        Mul,
    }
    enum Task<'a> {
        Visit(&'a ProofExpr),
        Neg,
        Bin(AffineOp),
    }

    let mut tasks = vec![Task::Visit(expr)];
    let mut vals: Vec<AffineForm> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(node) => match node {
                ProofExpr::Val(ProofVal::Int(n)) => vals.push(AffineForm::constant(n.clone())),
                ProofExpr::Var(sym) => {
                    let &idx = var_to_idx.get(sym)?;
                    vals.push(AffineForm::var(idx));
                }
                ProofExpr::Unary { op: UnOp::Neg, arg } => {
                    tasks.push(Task::Neg);
                    tasks.push(Task::Visit(arg));
                }
                ProofExpr::Binary { op, lhs, rhs } => {
                    let aop = match op {
                        BinOp::Add => AffineOp::Add,
                        BinOp::Sub => AffineOp::Sub,
                        BinOp::Mul => AffineOp::Mul,
                        _ => return None,
                    };
                    tasks.push(Task::Bin(aop));
                    tasks.push(Task::Visit(rhs));
                    tasks.push(Task::Visit(lhs));
                }
                _ => return None,
            },
            Task::Neg => {
                let a = pop_affine(&mut vals);
                vals.push(a.neg());
            }
            Task::Bin(op) => {
                let b = pop_affine(&mut vals);
                let a = pop_affine(&mut vals);
                let combined = match op {
                    AffineOp::Add => a.add(&b),
                    AffineOp::Sub => a.sub(&b),
                    AffineOp::Mul => {
                        if a.is_constant() {
                            b.scale(&a.constant)
                        } else if b.is_constant() {
                            a.scale(&b.constant)
                        } else {
                            return None;
                        }
                    }
                };
                vals.push(combined);
            }
        }
    }
    Some(pop_affine(&mut vals))
}

fn pop_affine(vals: &mut Vec<AffineForm>) -> AffineForm {
    match vals.pop() {
        Some(a) => a,
        None => AffineForm::constant(Int::zero()),
    }
}
