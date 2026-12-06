//! Commutative spine sorting via `assoc`/`comm` rewrites and contiguous
//! `ProofTerm::Chain` witness assembly for `norm_chain`.

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_intern::SymId;
use zed_verify::{
    ChainKind, LawId, PathStep, ProofExpr, ProofPath, ProofTerm, RewriteDir, expr_digest,
};

use super::DecidesError;
use super::norm_chain::{MonoidNormConfig, ReflectMeter, estimate_expr_bytes};

pub(super) struct RewriteRecord {
    pub(super) rule: LawId,
    pub(super) direction: RewriteDir,
    pub(super) sub_path: Vec<PathStep>,
    pub(super) bindings: Vec<(SymId, ProofExpr)>,
    pub(super) after: ProofExpr,
}

/// Sorts a right-associated commutative spine incrementally using precomputed
/// leaf BLAKE3 keys (hashed once in `O(N)`, zero repeated hashing or root scans)
/// and adjacent `assoc`/`comm` witness rewrites.
#[expect(
    clippy::too_many_arguments,
    reason = "sorts a right-associated commutative spine using prehashed keys and assoc/comm rewrites"
)]
pub(super) fn sort_spine_with_swaps(
    cur: &mut ProofExpr,
    op: SymId,
    assoc_law: LawId,
    assoc_b: &[SymId],
    comm_law: LawId,
    comm_b: &[SymId],
    steps: &mut Vec<RewriteRecord>,
    meter: &mut ReflectMeter,
) -> Result<(), DecidesError> {
    let mut items = extract_spine_leaves_with_keys(cur, op);
    if items.len() < 2 {
        return Ok(());
    }
    for i in 1..items.len() {
        let mut j = i;
        while j > 0 && items[j - 1].0 > items[j].0 {
            meter.tick(1)?;
            let path = vec![PathStep::CallArg(1); j - 1];
            let a = items[j - 1].1.clone();
            let b = items[j].1.clone();
            if let Some(((_, last), prefix)) = items[j + 1..].split_last() {
                let rest = rebuild_right_spine(op, prefix, last);
                swap_adjacent_with_rest(
                    cur, op, assoc_law, assoc_b, comm_law, comm_b, &path, a, b, rest, steps, meter,
                )?;
            } else {
                let s1 = ProofExpr::call(op, vec![b.clone(), a.clone()]);
                let after = replace_at(cur, &path, s1);
                meter.tick(1)?;
                meter.charge_bytes(estimate_expr_bytes(&after))?;
                steps.push(RewriteRecord {
                    rule: comm_law,
                    direction: RewriteDir::LeftToRight,
                    sub_path: path,
                    bindings: vec![(comm_b[0], a), (comm_b[1], b)],
                    after: after.clone(),
                });
                *cur = after;
            }
            items.swap(j - 1, j);
            j -= 1;
        }
    }
    Ok(())
}

fn extract_spine_leaves_with_keys(root: &ProofExpr, op: SymId) -> Vec<(Digest, ProofExpr)> {
    let mut leaves = Vec::new();
    let mut cur = root;
    while let ProofExpr::Call { func, args } = cur {
        if *func != op || args.len() != 2 {
            break;
        }
        leaves.push((expr_digest(&args[0]), args[0].clone()));
        cur = &args[1];
    }
    leaves.push((expr_digest(cur), cur.clone()));
    leaves
}

fn rebuild_right_spine(op: SymId, prefix: &[(Digest, ProofExpr)], last: &ProofExpr) -> ProofExpr {
    let mut acc = last.clone();
    for (_, leaf) in prefix.iter().rev() {
        acc = ProofExpr::call(op, vec![leaf.clone(), acc]);
    }
    acc
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits the 3-step assoc-comm-assoc adjacent swap witness in a right-associated spine"
)]
fn swap_adjacent_with_rest(
    cur: &mut ProofExpr,
    op: SymId,
    assoc_law: LawId,
    assoc_b: &[SymId],
    comm_law: LawId,
    comm_b: &[SymId],
    path: &[PathStep],
    a: ProofExpr,
    b: ProofExpr,
    rest: ProofExpr,
    steps: &mut Vec<RewriteRecord>,
    meter: &mut ReflectMeter,
) -> Result<(), DecidesError> {
    // 1. op(a, op(b, rest)) -> op(op(a, b), rest) [assoc R2L]
    let s1 = ProofExpr::call(
        op,
        vec![
            ProofExpr::call(op, vec![a.clone(), b.clone()]),
            rest.clone(),
        ],
    );
    let after1 = replace_at(cur, path, s1);
    meter.tick(1)?;
    meter.charge_bytes(estimate_expr_bytes(&after1))?;
    steps.push(RewriteRecord {
        rule: assoc_law,
        direction: RewriteDir::RightToLeft,
        sub_path: path.to_vec(),
        bindings: vec![
            (assoc_b[0], a.clone()),
            (assoc_b[1], b.clone()),
            (assoc_b[2], rest.clone()),
        ],
        after: after1.clone(),
    });
    *cur = after1;

    // 2. op(op(a, b), rest) -> op(op(b, a), rest) [comm L2R at path + CallArg(0)]
    let mut left_path = path.to_vec();
    left_path.push(PathStep::CallArg(0));
    let s2 = ProofExpr::call(op, vec![b.clone(), a.clone()]);
    let after2 = replace_at(cur, &left_path, s2);
    meter.tick(1)?;
    meter.charge_bytes(estimate_expr_bytes(&after2))?;
    steps.push(RewriteRecord {
        rule: comm_law,
        direction: RewriteDir::LeftToRight,
        sub_path: left_path,
        bindings: vec![(comm_b[0], a.clone()), (comm_b[1], b.clone())],
        after: after2.clone(),
    });
    *cur = after2;

    // 3. op(op(b, a), rest) -> op(b, op(a, rest)) [assoc L2R]
    let s3 = ProofExpr::call(
        op,
        vec![
            b.clone(),
            ProofExpr::call(op, vec![a.clone(), rest.clone()]),
        ],
    );
    let after3 = replace_at(cur, path, s3);
    meter.tick(1)?;
    meter.charge_bytes(estimate_expr_bytes(&after3))?;
    steps.push(RewriteRecord {
        rule: assoc_law,
        direction: RewriteDir::LeftToRight,
        sub_path: path.to_vec(),
        bindings: vec![(assoc_b[0], b), (assoc_b[1], a), (assoc_b[2], rest)],
        after: after3.clone(),
    });
    *cur = after3;
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "assembles a contiguous ProofTerm::Chain from LHS and RHS rewrite traces"
)]
pub(super) fn assemble_chain_proof(
    lhs: &ProofExpr,
    rhs: &ProofExpr,
    lhs_steps: &[RewriteRecord],
    rhs_steps: &[RewriteRecord],
    cfg: MonoidNormConfig,
    lid_b: Option<SymId>,
    goal: &ProofExpr,
    meter: &mut ReflectMeter,
) -> Result<ProofTerm, DecidesError> {
    if lhs_steps.is_empty() && rhs_steps.is_empty() {
        return assemble_zero_step_proof(lhs, rhs, cfg, lid_b, goal);
    }
    let total = lhs_steps.len() + rhs_steps.len();
    let mut claims = Vec::with_capacity(total + 1);
    let mut steps = Vec::with_capacity(total);
    claims.push(lhs.clone());
    for rec in lhs_steps {
        meter.tick(1)?;
        let mut p = Vec::with_capacity(rec.sub_path.len() + 1);
        p.push(PathStep::BinaryLhs);
        p.extend_from_slice(&rec.sub_path);
        steps.push(ProofTerm::Rewrite {
            rule: rec.rule,
            direction: rec.direction,
            at: ProofPath(p),
            bindings: rec.bindings.clone(),
        });
        claims.push(rec.after.clone());
    }
    for j in (0..rhs_steps.len()).rev() {
        meter.tick(1)?;
        let rec = &rhs_steps[j];
        let prev_rhs = if j == 0 {
            rhs.clone()
        } else {
            rhs_steps[j - 1].after.clone()
        };
        let mut p = Vec::with_capacity(rec.sub_path.len() + 1);
        p.push(PathStep::BinaryRhs);
        p.extend_from_slice(&rec.sub_path);
        steps.push(ProofTerm::Rewrite {
            rule: rec.rule,
            direction: rec.direction,
            at: ProofPath(p),
            bindings: rec.bindings.clone(),
        });
        claims.push(prev_rhs);
    }
    Ok(ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims,
        steps,
    })
}

fn assemble_zero_step_proof(
    lhs: &ProofExpr,
    rhs: &ProofExpr,
    cfg: MonoidNormConfig,
    lid_b: Option<SymId>,
    goal: &ProofExpr,
) -> Result<ProofTerm, DecidesError> {
    if let Some(taut) = cfg.tautology_law {
        return Ok(ProofTerm::Reflect {
            sound: taut,
            formula_digest: expr_digest(goal),
            formula: Box::new(goal.clone()),
        });
    }
    if let (Some(id_sym), Some(lid_law), Some(b)) = (cfg.identity, cfg.left_id_law, lid_b) {
        let lifted = ProofExpr::call(
            cfg.op,
            vec![ProofExpr::call(id_sym, Vec::new()), lhs.clone()],
        );
        return Ok(ProofTerm::Chain {
            kind: ChainKind::Equality,
            claims: vec![lhs.clone(), lifted, rhs.clone()],
            steps: vec![
                ProofTerm::Rewrite {
                    rule: lid_law,
                    direction: RewriteDir::RightToLeft,
                    at: ProofPath(vec![PathStep::BinaryLhs]),
                    bindings: vec![(b, lhs.clone())],
                },
                ProofTerm::Rewrite {
                    rule: lid_law,
                    direction: RewriteDir::LeftToRight,
                    at: ProofPath(vec![PathStep::BinaryLhs]),
                    bindings: vec![(b, rhs.clone())],
                },
            ],
        });
    }
    Err(DecidesError::ChainConversion {
        detail: "zero-step identity requires either a `left_id_law` or `tautology_law`".to_owned(),
    })
}

pub(super) fn replace_at(root: &ProofExpr, path: &[PathStep], replacement: ProofExpr) -> ProofExpr {
    let mut out = root.clone();
    let mut cursor = &mut out;
    for &step in path {
        if let (ProofExpr::Call { args, .. }, PathStep::CallArg(i)) = (cursor, step)
            && let Some(slot) = args.get_mut(i as usize)
        {
            cursor = slot;
        } else {
            return out;
        }
    }
    *cursor = replacement;
    out
}
