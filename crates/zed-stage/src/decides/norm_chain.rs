//! Strictly iterative, `StageLimits(W, M)`-metered witness-producing monoid and
//! commutative-monoid normalizers emitting verifiable `ProofTerm::Chain`
//! certificates checked independently by [`zed_verify::ProofKernel`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_verify::{
    BinOp, LawContext, LawId, PathStep, ProofExpr, ProofKernel, ProofTerm, RewriteDir, Theorem,
};

use crate::StageLimits;

use super::DecidesError;
use super::norm_sort::{RewriteRecord, assemble_chain_proof, replace_at, sort_spine_with_swaps};

/// Configuration for witness-producing monoid / commutative-monoid normalization.
#[derive(Clone, Copy, Debug)]
pub(super) struct MonoidNormConfig {
    pub(super) op: SymId,
    pub(super) identity: Option<SymId>,
    pub(super) assoc_law: LawId,
    pub(super) comm_law: Option<LawId>,
    pub(super) left_id_law: Option<LawId>,
    pub(super) right_id_law: Option<LawId>,
    pub(super) tautology_law: Option<LawId>,
}

/// Metered work + memory counter tracking every normalization step against [`StageLimits`].
pub(super) struct ReflectMeter {
    pub(super) work_used: u64,
    pub(super) mem_used: usize,
    limits: StageLimits,
}

impl ReflectMeter {
    pub(super) const fn new(limits: StageLimits) -> Self {
        Self {
            work_used: 0,
            mem_used: 0,
            limits,
        }
    }

    pub(super) fn tick(&mut self, steps: u64) -> Result<(), DecidesError> {
        self.work_used = self.work_used.saturating_add(steps);
        if self.work_used > self.limits.work_limit {
            Err(DecidesError::WorkLimitExceeded {
                limit: self.limits.work_limit,
                used: self.work_used,
            })
        } else {
            Ok(())
        }
    }

    pub(super) fn charge_bytes(&mut self, bytes: usize) -> Result<(), DecidesError> {
        self.mem_used = self.mem_used.saturating_add(bytes);
        if self.mem_used > self.limits.mem_limit_bytes {
            Err(DecidesError::MemoryLimitExceeded {
                limit: self.limits.mem_limit_bytes,
                used: self.mem_used,
            })
        } else {
            Ok(())
        }
    }
}

/// Normalizes both sides of `goal: lhs == rhs` using the theory's associative /
/// commutative / identity laws under `StageLimits(W, M)`, emits a complete
/// `ProofTerm::Chain`, and independently verifies it via [`ProofKernel::verify`].
pub(super) fn run_monoid_normalizer(
    name: &str,
    cfg: MonoidNormConfig,
    law_ctx: &LawContext,
    goal: &ProofExpr,
    meter: &mut ReflectMeter,
) -> Result<(Theorem, ProofTerm), DecidesError> {
    let ProofExpr::Binary {
        op: BinOp::Eq,
        lhs,
        rhs,
    } = goal
    else {
        return Err(DecidesError::NormalizerRefuted {
            name: name.to_owned(),
            detail: "monoid normalizer requires an equality goal `lhs == rhs`".to_owned(),
        });
    };
    let assoc_binders = law_binders(law_ctx, cfg.assoc_law, 3, name)?;
    let comm_binders = match cfg.comm_law {
        Some(c) => Some(law_binders(law_ctx, c, 2, name)?),
        None => None,
    };
    let lid_binder = match cfg.left_id_law {
        Some(l) => Some(law_binders(law_ctx, l, 1, name)?[0]),
        None => None,
    };
    let rid_binder = match cfg.right_id_law {
        Some(r) => Some(law_binders(law_ctx, r, 1, name)?[0]),
        None => None,
    };

    let (lhs_nf, lhs_steps) = normalize_side(
        lhs,
        cfg,
        &assoc_binders,
        comm_binders.as_deref(),
        lid_binder,
        rid_binder,
        meter,
    )?;
    let (rhs_nf, rhs_steps) = normalize_side(
        rhs,
        cfg,
        &assoc_binders,
        comm_binders.as_deref(),
        lid_binder,
        rid_binder,
        meter,
    )?;

    if lhs_nf != rhs_nf {
        return Err(DecidesError::NormalizerRefuted {
            name: name.to_owned(),
            detail: "normalized LHS and RHS do not match".to_owned(),
        });
    }

    let proof = assemble_chain_proof(
        lhs, rhs, &lhs_steps, &rhs_steps, cfg, lid_binder, goal, meter,
    )?;
    let theorem = ProofKernel::verify(law_ctx, goal, &proof)?;
    Ok((theorem, proof))
}

fn law_binders(
    ctx: &LawContext,
    id: LawId,
    expected: usize,
    name: &str,
) -> Result<Vec<SymId>, DecidesError> {
    let Some(law) = ctx.get(id) else {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: format!("theory rewrite law {id:?} missing from `LawContext`"),
        });
    };
    if law.binders().len() != expected {
        return Err(DecidesError::SoundnessLawInvalid {
            name: name.to_owned(),
            detail: format!(
                "theory rewrite law {id:?} expected {expected} binders, found {}",
                law.binders().len()
            ),
        });
    }
    Ok(law.binders().to_vec())
}

fn normalize_side(
    start: &ProofExpr,
    cfg: MonoidNormConfig,
    assoc_b: &[SymId],
    comm_b: Option<&[SymId]>,
    lid_b: Option<SymId>,
    rid_b: Option<SymId>,
    meter: &mut ReflectMeter,
) -> Result<(ProofExpr, Vec<RewriteRecord>), DecidesError> {
    let mut cur = start.clone();
    let mut steps = Vec::new();
    meter.charge_bytes(estimate_expr_bytes(&cur))?;
    flatten_spine_incremental(&mut cur, cfg, assoc_b, lid_b, rid_b, &mut steps, meter)?;
    if let (Some(comm_law), Some(cb)) = (cfg.comm_law, comm_b) {
        sort_spine_with_swaps(
            &mut cur,
            cfg.op,
            cfg.assoc_law,
            assoc_b,
            comm_law,
            cb,
            &mut steps,
            meter,
        )?;
    }
    Ok((cur, steps))
}

/// Incrementally flattens `cur` to a right-associated spine while eliminating
/// identities using an explicit right-spine cursor (zero root restarts).
///
/// Note: each emitted `ProofTerm::Chain` step records the full claim term as
/// required by `zed_verify::ProofKernel`'s explicit flat-claim `Chain` format.
fn flatten_spine_incremental(
    cur: &mut ProofExpr,
    cfg: MonoidNormConfig,
    assoc_b: &[SymId],
    lid_b: Option<SymId>,
    rid_b: Option<SymId>,
    steps: &mut Vec<RewriteRecord>,
    meter: &mut ReflectMeter,
) -> Result<(), DecidesError> {
    let mut path: Vec<PathStep> = Vec::new();
    loop {
        meter.tick(1)?;
        let ProofExpr::Call { func, args } = node_at_right_spine(cur, path.len()) else {
            break;
        };
        if *func != cfg.op || args.len() != 2 {
            break;
        }
        if let Some(rec) = try_id_or_assoc(cur, &path, args, cfg, assoc_b, lid_b, rid_b) {
            let after = rec.after.clone();
            meter.charge_bytes(estimate_expr_bytes(&after))?;
            steps.push(rec);
            *cur = after;
            // If reducing a sub-spine exposed an identity right child, step back one level.
            if !path.is_empty()
                && let Some(id_sym) = cfg.identity
                && is_const_call(node_at_right_spine(cur, path.len()), id_sym)
            {
                path.pop();
            }
            continue;
        }
        path.push(PathStep::CallArg(1));
    }
    Ok(())
}

fn node_at_right_spine(mut cur: &ProofExpr, depth: usize) -> &ProofExpr {
    for _ in 0..depth {
        if let ProofExpr::Call { args, .. } = cur
            && let Some(rhs) = args.get(1)
        {
            cur = rhs;
        }
    }
    cur
}

fn try_id_or_assoc(
    root: &ProofExpr,
    path: &[PathStep],
    args: &[ProofExpr],
    cfg: MonoidNormConfig,
    assoc_b: &[SymId],
    lid_b: Option<SymId>,
    rid_b: Option<SymId>,
) -> Option<RewriteRecord> {
    if let (Some(id_sym), Some(lid_law), Some(b)) = (cfg.identity, cfg.left_id_law, lid_b)
        && is_const_call(&args[0], id_sym)
    {
        let repl = args[1].clone();
        let after = replace_at(root, path, repl.clone());
        return Some(RewriteRecord {
            rule: lid_law,
            direction: RewriteDir::LeftToRight,
            sub_path: path.to_vec(),
            bindings: vec![(b, repl)],
            after,
        });
    }
    if let ProofExpr::Call {
        func: inner_f,
        args: inner_a,
    } = &args[0]
        && *inner_f == cfg.op
        && inner_a.len() == 2
    {
        let (a, b, c) = (inner_a[0].clone(), inner_a[1].clone(), args[1].clone());
        let repl = ProofExpr::call(
            cfg.op,
            vec![
                a.clone(),
                ProofExpr::call(cfg.op, vec![b.clone(), c.clone()]),
            ],
        );
        let after = replace_at(root, path, repl);
        return Some(RewriteRecord {
            rule: cfg.assoc_law,
            direction: RewriteDir::LeftToRight,
            sub_path: path.to_vec(),
            bindings: vec![(assoc_b[0], a), (assoc_b[1], b), (assoc_b[2], c)],
            after,
        });
    }
    if let (Some(id_sym), Some(rid_law), Some(b)) = (cfg.identity, cfg.right_id_law, rid_b)
        && is_const_call(&args[1], id_sym)
    {
        let repl = args[0].clone();
        let after = replace_at(root, path, repl.clone());
        return Some(RewriteRecord {
            rule: rid_law,
            direction: RewriteDir::LeftToRight,
            sub_path: path.to_vec(),
            bindings: vec![(b, repl)],
            after,
        });
    }
    None
}

fn is_const_call(expr: &ProofExpr, sym: SymId) -> bool {
    matches!(expr, ProofExpr::Call { func, args } if *func == sym && args.is_empty())
}

/// Strictly iterative byte-footprint estimate for [`ProofExpr`] used in `StageLimits(W, M)`.
pub(super) fn estimate_expr_bytes(expr: &ProofExpr) -> usize {
    let mut bytes = 0usize;
    let mut stack = vec![expr];
    while let Some(node) = stack.pop() {
        bytes = bytes.saturating_add(48);
        match node {
            ProofExpr::Val(_) | ProofExpr::Var(_) => {}
            ProofExpr::Unary { arg, .. } => stack.push(arg),
            ProofExpr::Binary { lhs, rhs, .. } => {
                stack.push(rhs);
                stack.push(lhs);
            }
            ProofExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                stack.push(else_branch);
                stack.push(then_branch);
                stack.push(cond);
            }
            ProofExpr::Tuple(xs) | ProofExpr::Call { args: xs, .. } => {
                bytes = bytes.saturating_add(xs.len().saturating_mul(24));
                for x in xs.iter().rev() {
                    stack.push(x);
                }
            }
            ProofExpr::Let { value, body, .. } => {
                stack.push(body);
                stack.push(value);
            }
        }
    }
    bytes
}
