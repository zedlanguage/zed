//! `L2.7b` or-pattern per-alternative reachability (Maranget §6.2), `O(n)`
//! top-level or-chain checking, and guarded or-pattern disjointness checks.

use std::collections::BTreeMap;
use std::ops::Bound as RangeBound;

use zed_domains::Bound;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, MatchArm, Pat, PatId};
use zed_types::{
    ArmResidueSnapshot, MatchTracker, PatArena, TypeArena, TypeId, TypeNode, find_witness,
    format_witness, is_empty, narrow_union_type,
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
    let tracker_res = MatchTracker::new(&mut env.arena, rem_ty);
    let Some(mut leaf_tracker) = unwrap_leaf_tracker(env, tracker_res, arm.span) else {
        return;
    };
    let check_overlap = arm.guard.is_some() && pat_has_binders(inputs.ast, arm.pat, false);
    let mut overlap_reported = false;
    let mut overlap_idx = GuardedOverlapIndex::default();
    for (idx, &leaf_pid) in leaves.iter().enumerate() {
        let Some(&leaf_pat_idx) = lowered.ast_to_pat.get(&leaf_pid) else {
            continue;
        };
        let leaf_span = inputs.ast.pat_span(leaf_pid).unwrap_or(arm.span);
        if check_overlap && !overlap_reported {
            let (leaf_acc, _) = pats.pat_types(&mut env.arena, leaf_pat_idx);
            overlap_reported = step_guarded_overlap(
                &mut overlap_idx,
                env,
                inputs,
                (rem_ty, leaf_acc),
                (arm.span, leaf_span),
                Some((arm, top_alts)),
            );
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
    let mut overlap_idx = GuardedOverlapIndex::default();
    for &alt_pid in alts {
        let Some(&alt_idx) = lowered.ast_to_pat.get(&alt_pid) else {
            continue;
        };
        let (alt_acc, _) = pats.pat_types(&mut env.arena, alt_idx);
        if step_guarded_overlap(
            &mut overlap_idx,
            env,
            inputs,
            (site.local_ctx_ty, alt_acc),
            (site.span, site.span),
            None,
        ) {
            return;
        }
    }
}

pub(crate) fn unwrap_leaf_tracker(
    env: &mut TypeEnv,
    res: Result<MatchTracker, zed_types::TypeRefusal>,
    span: Span,
) -> Option<MatchTracker> {
    match res {
        Ok(tracker) => Some(tracker),
        Err(refusal) => {
            env.push_diag(refusal_diag(span, &refusal));
            None
        }
    }
}

pub(crate) fn step_guarded_overlap(
    overlap_idx: &mut GuardedOverlapIndex,
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    tys: (TypeId, TypeId),
    spans: (Span, Span),
    split_ctx: Option<(MatchArm, &[PatId])>,
) -> bool {
    let (ctx_ty, acc) = tys;
    let (diag_span, refusal_span) = spans;
    match overlap_idx.check_and_insert(&mut env.arena, ctx_ty, acc) {
        Ok(Some(hit)) => {
            let wit = match find_witness(&mut env.arena, inputs.interner, hit) {
                Ok(Some(w)) => format_witness(&env.arena, inputs.interner, &w),
                _ => "_".to_owned(),
            };
            let repairs = split_ctx.map_or_else(Vec::new, |(arm, alts)| {
                synthesize_guarded_or_split_repair(inputs.ast, inputs.source, arm, alts)
            });
            env.push_diag(guarded_or_pat_overlap_diag(diag_span, &wit, repairs));
            true
        }
        Ok(None) => false,
        Err(refusal) => {
            env.push_diag(refusal_diag(refusal_span, &refusal));
            true
        }
    }
}

/// Discriminant-indexed incremental overlap detector for guarded or-patterns.
///
/// Provably identical to checking `!is_empty(ctx_ty & acc & union(prev_accepts))`
/// on every alternative, while running in `O(1)` / `O(log n)` per alternative
/// across disjoint atom, payload-atom, boolean, integer-interval, and
/// atom-discriminated record alternatives.
#[derive(Default)]
pub(crate) struct GuardedOverlapIndex {
    bare_atoms: FastHashMap<SymId, Vec<TypeId>>,
    payload_atoms: FastHashMap<SymId, Vec<TypeId>>,
    bools: [Vec<TypeId>; 2],
    /// Strictly pairwise-disjoint `[lo, hi]` integer ranges; any overlapping
    /// range that survived due to a narrower `ctx_ty` is routed to `wide`.
    int_ranges: BTreeMap<Int, (Int, TypeId)>,
    rec_disc_field: Option<SymId>,
    rec_by_tag: FastHashMap<SymId, Vec<TypeId>>,
    wide: Vec<TypeId>,
    all: Vec<TypeId>,
}

enum OverlapBucket {
    BareAtom(SymId),
    PayloadAtom(SymId),
    BoolLit(bool),
    IntRange(Int, Int),
    DiscRecord(SymId, SymId),
    Wide,
}

impl GuardedOverlapIndex {
    fn check_and_insert(
        &mut self,
        arena: &mut TypeArena,
        ctx_ty: TypeId,
        acc: TypeId,
    ) -> Result<Option<TypeId>, zed_types::TypeRefusal> {
        let bucket = self.classify(arena, acc);
        let cands = self.collect_candidates(&bucket);
        if !cands.is_empty() {
            let prev_u = arena.union(cands);
            let hit = arena.inter([ctx_ty, acc, prev_u]);
            if !is_empty(arena, hit)? {
                return Ok(Some(hit));
            }
        }
        self.insert(bucket, acc);
        Ok(None)
    }

    fn classify(&self, arena: &TypeArena, acc: TypeId) -> OverlapBucket {
        match arena.get(acc) {
            Some(TypeNode::Atom(tag)) => OverlapBucket::BareAtom(*tag),
            Some(TypeNode::AtomPayload { tag, .. }) => OverlapBucket::PayloadAtom(*tag),
            Some(TypeNode::BoolLit(b)) => OverlapBucket::BoolLit(*b),
            Some(TypeNode::Int(dom)) => {
                if let zed_domains::Interval::Range {
                    lo: Bound::Finite(lo),
                    hi: Bound::Finite(hi),
                } = dom.interval()
                {
                    OverlapBucket::IntRange(lo.clone(), hi.clone())
                } else {
                    OverlapBucket::Wide
                }
            }
            Some(TypeNode::Record(rec)) => {
                if let Some(df) = self.rec_disc_field {
                    if let Some(fty) = rec.field(df)
                        && let Some(TypeNode::Atom(tag)) = arena.get(fty)
                    {
                        return OverlapBucket::DiscRecord(df, *tag);
                    }
                    return OverlapBucket::Wide;
                }
                for f in &rec.fields {
                    if let Some(TypeNode::Atom(tag)) = arena.get(f.ty) {
                        return OverlapBucket::DiscRecord(f.name, *tag);
                    }
                }
                OverlapBucket::Wide
            }
            _ => OverlapBucket::Wide,
        }
    }

    fn collect_candidates(&self, bucket: &OverlapBucket) -> Vec<TypeId> {
        let mut out = Vec::new();
        match bucket {
            OverlapBucket::BareAtom(tag) => {
                if let Some(v) = self.bare_atoms.get(tag) {
                    out.extend_from_slice(v);
                }
                out.extend_from_slice(&self.wide);
            }
            OverlapBucket::PayloadAtom(tag) => {
                if let Some(v) = self.payload_atoms.get(tag) {
                    out.extend_from_slice(v);
                }
                out.extend_from_slice(&self.wide);
            }
            OverlapBucket::BoolLit(b) => {
                out.extend_from_slice(&self.bools[usize::from(*b)]);
                out.extend_from_slice(&self.wide);
            }
            OverlapBucket::IntRange(lo, hi) => {
                if let Some((_, (prev_hi, ty))) = self.int_ranges.range(..=lo.clone()).next_back()
                    && prev_hi >= lo
                {
                    out.push(*ty);
                }
                for (k_lo, (_, ty)) in self
                    .int_ranges
                    .range((RangeBound::Excluded(lo.clone()), RangeBound::Unbounded))
                {
                    if k_lo > hi {
                        break;
                    }
                    out.push(*ty);
                }
                out.extend_from_slice(&self.wide);
            }
            OverlapBucket::DiscRecord(_, tag) => {
                if let Some(v) = self.rec_by_tag.get(tag) {
                    out.extend_from_slice(v);
                }
                out.extend_from_slice(&self.wide);
            }
            OverlapBucket::Wide => {
                out.extend_from_slice(&self.all);
            }
        }
        out
    }

    fn insert(&mut self, bucket: OverlapBucket, acc: TypeId) {
        self.all.push(acc);
        match bucket {
            OverlapBucket::BareAtom(tag) => self.bare_atoms.entry(tag).or_default().push(acc),
            OverlapBucket::PayloadAtom(tag) => self.payload_atoms.entry(tag).or_default().push(acc),
            OverlapBucket::BoolLit(b) => self.bools[usize::from(b)].push(acc),
            OverlapBucket::IntRange(lo, hi) => {
                let overlaps_prev = self
                    .int_ranges
                    .range(..=lo.clone())
                    .next_back()
                    .is_some_and(|(_, (prev_hi, _))| prev_hi >= &lo);
                let overlaps_next = self
                    .int_ranges
                    .range(lo.clone()..)
                    .next()
                    .is_some_and(|(next_lo, _)| next_lo <= &hi);
                if overlaps_prev || overlaps_next {
                    self.wide.push(acc);
                } else {
                    self.int_ranges.insert(lo, (hi, acc));
                }
            }
            OverlapBucket::DiscRecord(field, tag) => {
                if self.rec_disc_field.is_none() {
                    self.rec_disc_field = Some(field);
                }
                self.rec_by_tag.entry(tag).or_default().push(acc);
            }
            OverlapBucket::Wide => self.wide.push(acc),
        }
    }
}

/// `O(1)` lookup index over a flat union of `Atom` / `AtomPayload` variants so
/// large `Pat::Or` chains avoid scanning every union arm per alternative.
pub(crate) struct FlatAtomUnionIndex {
    source_ty: TypeId,
    payloads: FastHashMap<SymId, Vec<TypeId>>,
}

impl FlatAtomUnionIndex {
    /// Builds an index when `ty` is a union of at least 4 pure atom /
    /// atom-payload variants; returns `None` for small or heterogeneous types.
    pub(crate) fn try_build(arena: &TypeArena, ty: TypeId) -> Option<Self> {
        let Some(TypeNode::Union(members)) = arena.get(ty) else {
            return None;
        };
        if members.len() < 4 {
            return None;
        }
        let mut payloads: FastHashMap<SymId, Vec<TypeId>> = FastHashMap::default();
        for &m in members {
            match arena.get(m)? {
                TypeNode::Atom(_) => {}
                TypeNode::AtomPayload { tag, payload } => {
                    payloads.entry(*tag).or_default().push(*payload);
                }
                _ => return None,
            }
        }
        Some(Self {
            source_ty: ty,
            payloads,
        })
    }

    pub(crate) fn source_ty(&self) -> TypeId {
        self.source_ty
    }

    /// Exact `O(1)` equivalent of `project_atom_payload(arena, source_ty, name)`.
    pub(crate) fn project_payload(&self, arena: &mut TypeArena, name: SymId) -> TypeId {
        let Some(pays) = self.payloads.get(&name) else {
            return arena.never;
        };
        if pays.len() == 1 {
            pays[0]
        } else {
            arena.union(pays.iter().copied())
        }
    }

    /// Exact `O(1)` equivalent of `narrow_union_type(arena, source_ty, accept_ty)`
    /// for single-tag `AtomPayload` acceptance types.
    pub(crate) fn narrow_atom(&self, arena: &mut TypeArena, accept_ty: TypeId) -> Option<TypeId> {
        let TypeNode::AtomPayload { tag, payload } = arena.get(accept_ty).cloned()? else {
            return None;
        };
        let pay_ty = self.project_payload(arena, tag);
        if pay_ty == arena.never {
            return Some(arena.never);
        }
        if payload == arena.any {
            Some(arena.atom_payload(tag, pay_ty))
        } else {
            let atom_ty = arena.atom_payload(tag, pay_ty);
            narrow_union_type(arena, atom_ty, accept_ty).ok()
        }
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

pub(crate) fn pat_has_binders(ast: &AstArena, root: PatId, include_or: bool) -> bool {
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
            Pat::Or(_) if include_or => return true,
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
