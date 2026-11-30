//! `L2.7b` or-pattern per-alternative reachability (Maranget §6.2), `O(n)`
//! top-level or-chain checking, and guarded or-pattern disjointness checks.

use zed_span::Span;
use zed_syntax::ast::{AstArena, MatchArm, Pat, PatId};
use zed_types::{
    ArmResidueSnapshot, MatchTracker, PatArena, TypeId, find_witness, format_witness, is_empty,
};

use crate::diag::{guarded_or_pat_overlap_diag, refusal_diag, unreachable_match_arm_diag};
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::match_bind::OrSiteInfo;
use crate::match_pat::LoweredArmPat;
use crate::match_repairs::synthesize_guarded_or_split_repair;

/// Runs per-alternative reachability and guarded binder-disjointness checks
/// across every `Pat::Or` site in `arm`.
pub(crate) fn check_arm_or_sites(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    snap: &ArmResidueSnapshot,
    lowered: &LoweredArmPat,
    arm: MatchArm,
    or_sites: &[OrSiteInfo],
) {
    if let Some(Pat::Or(top_alts)) = inputs.ast.pat(arm.pat) {
        check_top_or_chain(env, inputs, pats, snap, lowered, arm, top_alts);
    }

    for site in or_sites {
        if site.is_top_or_chain {
            continue;
        }
        let Some(Pat::Or(alts)) = inputs.ast.pat(site.ast_pat) else {
            continue;
        };
        for (alt_idx, &alt_pid) in alts.iter().enumerate() {
            match MatchTracker::check_or_alt_reachable(
                &mut env.arena,
                pats,
                snap,
                lowered.root,
                site.pat_idx,
                alt_idx,
                site.local_ctx_ty,
            ) {
                Ok(true) => {}
                Ok(false) => {
                    let alt_span = inputs.ast.pat_span(alt_pid).unwrap_or(site.span);
                    env.push_diag(unreachable_match_arm_diag(
                        alt_span,
                        "or-pattern alternative",
                        &[],
                        Vec::new(),
                    ));
                }
                Err(refusal) => env.push_diag(refusal_diag(site.span, &refusal)),
            }
        }
        if arm.guard.is_some() && site.binds_names {
            check_guarded_or_disjoint(env, inputs, pats, lowered, site, alts);
        }
    }
}

fn check_top_or_chain(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    snap: &ArmResidueSnapshot,
    lowered: &LoweredArmPat,
    arm: MatchArm,
    top_alts: &[PatId],
) {
    let leaves = flatten_ast_or_leaves(inputs.ast, arm.pat);
    let rem_ty = snap.remaining_type();
    let Ok(mut leaf_tracker) = MatchTracker::new(&mut env.arena, rem_ty) else {
        return;
    };
    let check_overlap = arm.guard.is_some() && pat_binds_any_name(inputs.ast, arm.pat);
    let mut overlap_reported = false;
    let mut prev_accepts: Vec<TypeId> = Vec::new();
    for (idx, &leaf_pid) in leaves.iter().enumerate() {
        let Some(&leaf_pat_idx) = lowered.ast_to_pat.get(&leaf_pid) else {
            continue;
        };
        let leaf_span = inputs.ast.pat_span(leaf_pid).unwrap_or(arm.span);
        if check_overlap && !overlap_reported {
            let (leaf_acc, _) = pats.pat_types(&mut env.arena, leaf_pat_idx);
            if !prev_accepts.is_empty() {
                let prev_u = env.arena.union(prev_accepts.clone());
                let hit = env.arena.inter([rem_ty, leaf_acc, prev_u]);
                if !is_empty(&env.arena, hit).unwrap_or(true) {
                    let wit = match find_witness(&mut env.arena, inputs.interner, hit) {
                        Ok(Some(w)) => format_witness(&env.arena, inputs.interner, &w),
                        _ => "_".to_owned(),
                    };
                    let repairs = synthesize_guarded_or_split_repair(
                        inputs.ast,
                        inputs.source,
                        arm,
                        top_alts,
                    );
                    env.push_diag(guarded_or_pat_overlap_diag(arm.span, &wit, repairs));
                    overlap_reported = true;
                }
            }
            prev_accepts.push(leaf_acc);
        }
        match leaf_tracker.check_arm(&mut env.arena, pats, idx, leaf_pat_idx, false) {
            Ok(out) if !out.reachable => {
                let cov: Vec<(Span, String)> = out
                    .covering_arms
                    .iter()
                    .filter_map(|&ci| {
                        leaves
                            .get(ci)
                            .and_then(|&p| inputs.ast.pat_span(p))
                            .map(|sp| (sp, format!("alternative #{}", ci + 1)))
                    })
                    .collect();
                env.push_diag(unreachable_match_arm_diag(
                    leaf_span,
                    "or-pattern alternative",
                    &cov,
                    Vec::new(),
                ));
            }
            Err(refusal) => env.push_diag(refusal_diag(leaf_span, &refusal)),
            Ok(_) => {}
        }
    }
}

fn check_guarded_or_disjoint(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pats: &PatArena,
    lowered: &LoweredArmPat,
    site: &OrSiteInfo,
    alts: &[PatId],
) {
    let mut prev_accepts = Vec::with_capacity(alts.len());
    for &alt_pid in alts {
        let Some(&alt_idx) = lowered.ast_to_pat.get(&alt_pid) else {
            continue;
        };
        let (alt_acc, _) = pats.pat_types(&mut env.arena, alt_idx);
        if !prev_accepts.is_empty() {
            let prev_u = env.arena.union(prev_accepts.clone());
            let overlap = env.arena.inter([site.local_ctx_ty, alt_acc, prev_u]);
            if !is_empty(&env.arena, overlap).unwrap_or(true) {
                let wit = match find_witness(&mut env.arena, inputs.interner, overlap) {
                    Ok(Some(w)) => format_witness(&env.arena, inputs.interner, &w),
                    _ => "_".to_owned(),
                };
                env.push_diag(guarded_or_pat_overlap_diag(site.span, &wit, Vec::new()));
                return;
            }
        }
        prev_accepts.push(alt_acc);
    }
}

fn flatten_ast_or_leaves(ast: &AstArena, root: PatId) -> Vec<PatId> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        if let Some(Pat::Or(alts)) = ast.pat(pid) {
            for &alt in alts.iter().rev() {
                stack.push(alt);
            }
        } else {
            out.push(pid);
        }
    }
    out
}

fn pat_binds_any_name(ast: &AstArena, root: PatId) -> bool {
    let mut stack = vec![root];
    while let Some(pid) = stack.pop() {
        let Some(pat) = ast.pat(pid) else {
            continue;
        };
        match pat {
            Pat::Name(_)
            | Pat::Is {
                binder: Some(_), ..
            }
            | Pat::List { rest: Some(_), .. } => return true,
            Pat::Tuple(items) | Pat::Or(items) | Pat::List { items, .. } => {
                stack.extend(items.iter().copied());
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                for f in fields {
                    match f.pat {
                        Some(sub) => stack.push(sub),
                        None => return true,
                    }
                }
                stack.extend(positional.iter().copied());
            }
            Pat::Record(fields) | Pat::Ctor { fields, .. } => {
                for f in fields {
                    match f.pat {
                        Some(sub) => stack.push(sub),
                        None => return true,
                    }
                }
            }
            _ => {}
        }
    }
    false
}
