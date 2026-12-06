//! Fail-closed `@fuel(n)` preservation and independent `zed-verify`
//! [`TerminationCert`] projection for recursive specialized SCCs emitted by
//! [`crate::spec_dedup`].
//!
//! Guarantees two soundness invariants without modifying `zed-driver` or
//! `rec_effects*.rs`:
//! 1. `@fuel(n)` clones that may invoke any fueled definition (directly,
//!    recursively, or through an unrolled finite call chain) preserve
//!    `CanonicalSpecId::Base(def)` so runtime `FuelLimits` are never bypassed.
//! 2. Every recursive specialized SCC derived from a certified base SCC in
//!    [`RecEffectsTable`] is either backed by a canonically encoded, decoded,
//!    and independently `zed-verify`-replayed [`TerminationCert`] appended to
//!    `rec_effects.sccs`, or collapsed fail-closed onto `Base(def)`.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_verify::{
    TerminationProofWitness, VerifiedCalleeContext, VerifiedCalleeInfo, ZirTerminationContext,
};
use zed_zir::{ApplyTarget, FuncId, NodeKind, PrimOp, RegionId, ZirModule};

use crate::rec_effects::{PublishedEndingVerdict, RecEffectsTable, VerifiedSccEffects};
use crate::spec_dedup::rec_cert_proj::try_certify_spec_scc;
use crate::spec_dedup::{DeduplicatedSpecUnit, SpecDedupEntry, SpecDedupInput};

/// Pre-lowering specialization safety policy computed from `@fuel(n)` verdicts
/// and verified recursive SCCs.
pub(crate) struct RecCertPolicy {
    pub(crate) preserve_base: Vec<bool>,
    pub(crate) protected_base_fids: FastHashSet<FuncId>,
    pub(crate) fueled_defs: FastHashMap<DefId, u64>,
}

/// Computes the initial `@fuel(n)` and certified-recursive-base safety policy
/// before Pass 1 candidate lowering (`O(V + E)`).
pub(crate) fn initial_rec_policy(
    input: &SpecDedupInput<'_>,
    rec_effects: Option<&RecEffectsTable>,
) -> RecCertPolicy {
    let mut fueled_defs: FastHashMap<DefId, u64> = FastHashMap::default();
    for (&def_id, verdict) in &input.typed.termination_table().verdicts {
        if let Some(limit) = verdict.fuel_limit {
            fueled_defs.insert(def_id, limit);
        }
    }
    let mut protected_base_fids: FastHashSet<FuncId> = FastHashSet::default();
    if let Some(fx) = rec_effects {
        for (&def_id, eff) in &fx.defs {
            if let PublishedEndingVerdict::FuelBounded { fuel, .. } = eff.ending {
                fueled_defs.insert(def_id, fuel);
            }
        }
        for scc in &fx.sccs {
            if scc.report.is_some()
                && scc
                    .cert
                    .as_ref()
                    .is_some_and(|c| !matches!(c.scc.proof, TerminationProofWitness::Acyclic))
            {
                for &d in &scc.members {
                    if let Some(&fid) = input.func_ids.get(d) {
                        protected_base_fids.insert(fid);
                    }
                }
            }
        }
    }
    let mut preserve_base = vec![false; input.spec.specs.len()];
    let mut fuel_roots = Vec::new();
    for &def_id in fueled_defs.keys() {
        if let Some(&fid) = input.func_ids.get(def_id) {
            protected_base_fids.insert(fid);
            fuel_roots.push(fid);
        }
    }
    if propagate_fuel_protected_bases(input.pre_spec, &fuel_roots, &mut protected_base_fids) {
        for (ci, outcome) in input.spec.specs.iter().enumerate() {
            if fueled_defs.contains_key(&outcome.def) {
                preserve_base[ci] = true;
            }
        }
    }

    RecCertPolicy {
        preserve_base,
        protected_base_fids,
        fueled_defs,
    }
}

/// Transitively adds every direct callee reachable from `fuel_roots` into
/// `protected_base_fids` (`O(V + E)` iterative) so no helper called inside an
/// active `@fuel(n)` scope can re-enter a fueled definition via an unfueled
/// clone. Returns `true` if any reachable body can invoke an indirect call or
/// callback-taking primitive, in which case all fueled clones collapse onto
/// `Base(def)`.
fn propagate_fuel_protected_bases(
    module: &ZirModule,
    fuel_roots: &[FuncId],
    protected_base_fids: &mut FastHashSet<FuncId>,
) -> bool {
    let mut work: Vec<FuncId> = fuel_roots.to_vec();
    let mut visited: FastHashSet<FuncId> = fuel_roots.iter().copied().collect();
    let mut indirect_possible = false;
    while let Some(fid) = work.pop() {
        let Some(func) = module.funcs.get(fid) else {
            continue;
        };
        walk_region_nodes(module, func.body, |kind| {
            match kind {
                NodeKind::Apply {
                    target: ApplyTarget::Direct(dst),
                } => {
                    protected_base_fids.insert(dst);
                    if visited.insert(dst) {
                        work.push(dst);
                    }
                }
                NodeKind::Apply {
                    target: ApplyTarget::Indirect,
                } => indirect_possible = true,
                NodeKind::Prim(op) if is_callback_prim(op) => indirect_possible = true,
                _ => {}
            }
            true
        });
    }
    indirect_possible
}

const fn is_callback_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Reindex
            | PrimOp::Group
            | PrimOp::Discard
            | PrimOp::SeqSliceByKey
            | PrimOp::SeqSort
            | PrimOp::SeqChunkBy
            | PrimOp::PrefixScan
            | PrimOp::Join3
            | PrimOp::JoinDiff
            | PrimOp::JoinNWay
    )
}

/// Returns every lowered `@fuel(n)` clone whose folded candidate body still
/// contains a fuel-consuming construct (`Apply`, `Theta`, or `Lambda`) and
/// therefore MUST collapse onto `Base(def)` so runtime `FuelLimits` are never
/// bypassed.
pub(crate) fn find_unsafe_fueled_clones(
    input: &SpecDedupInput<'_>,
    cand_mod: &ZirModule,
    clone_cand_fids: &[Option<FuncId>],
    fueled_defs: &FastHashMap<DefId, u64>,
) -> Vec<usize> {
    if fueled_defs.is_empty() {
        return Vec::new();
    }
    let mut unsafe_clones = Vec::new();
    for (ci, outcome) in input.spec.specs.iter().enumerate() {
        if !fueled_defs.contains_key(&outcome.def) {
            continue;
        }
        if let Some(cfid) = clone_cand_fids.get(ci).copied().flatten()
            && let Some(func) = cand_mod.funcs.get(cfid)
            && region_has_fuel_sensitive_op(cand_mod, func.body)
        {
            unsafe_clones.push(ci);
        }
    }
    unsafe_clones
}

fn region_has_fuel_sensitive_op(module: &ZirModule, root: RegionId) -> bool {
    let mut found = false;
    walk_region_nodes(module, root, |kind| {
        if matches!(
            kind,
            NodeKind::Apply { .. } | NodeKind::Theta { .. } | NodeKind::Lambda { .. }
        ) || matches!(kind, NodeKind::Prim(op) if is_callback_prim(op))
        {
            found = true;
            return false;
        }
        true
    });
    found
}

/// Certifies every specialized recursive SCC in `final_mod` derived from a
/// verified base SCC in `rec_effects` via independent `zed-verify` replay.
///
/// Returns clone indices that could not be certified and must collapse onto
/// `Base(def)`. When empty, all newly verified specialized SCC certificates
/// have been appended to `rec_effects.sccs`.
pub(crate) fn certify_specialized_rec_sccs(
    func_ids: &DenseMap<DefId, FuncId>,
    base_count: usize,
    dedup: &DeduplicatedSpecUnit,
    final_mod: &ZirModule,
    rec_effects: &mut RecEffectsTable,
    interner: &Interner,
) -> Vec<usize> {
    let rec_sccs = if rec_effects.sccs.is_empty() || dedup.table.shared_entries.is_empty() {
        Vec::new()
    } else {
        find_recursive_spec_sccs(final_mod, base_count)
    };
    if rec_sccs.is_empty() {
        return Vec::new();
    }

    let verified_by_def = index_verified_sccs(rec_effects);
    let shared_by_fid = index_shared_entries(dedup);
    let mut failed: Vec<usize> = Vec::new();
    let Ok(zctx) = ZirTerminationContext::new(final_mod, interner) else {
        for comp in &rec_sccs {
            failed.extend(comp_merged_clones(comp, &shared_by_fid));
        }
        return failed;
    };
    let mut callees = seed_verified_callees(func_ids, rec_effects, interner);
    let user_fids: FastHashSet<FuncId> = (0..final_mod.funcs.len())
        .map(|i| FuncId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    let mut next_scc_id = rec_effects
        .sccs
        .iter()
        .map(|s| s.scc_id)
        .max()
        .map_or(0, |m| m.saturating_add(1));

    let mut new_verified: Vec<VerifiedSccEffects> = Vec::new();
    for comp in &rec_sccs {
        let any_certified = comp.iter().any(|&fid| {
            shared_by_fid
                .get(&fid)
                .map(|e| e.source_def)
                .is_some_and(|d| verified_by_def.contains_key(&d))
        });
        if any_certified {
            if let Some(vscc) = try_certify_spec_scc(
                final_mod,
                &zctx,
                &mut callees,
                &user_fids,
                comp,
                &shared_by_fid,
                &verified_by_def,
                &rec_effects.sccs,
                next_scc_id,
                interner,
            ) {
                next_scc_id = next_scc_id.saturating_add(1);
                new_verified.push(vscc);
            } else {
                failed.extend(comp_merged_clones(comp, &shared_by_fid));
            }
        }
    }

    if failed.is_empty() {
        rec_effects.sccs.extend(new_verified);
    }
    failed
}

fn index_verified_sccs(rec_effects: &RecEffectsTable) -> FastHashMap<DefId, usize> {
    let mut map = FastHashMap::default();
    for (idx, scc) in rec_effects.sccs.iter().enumerate() {
        if scc.report.is_some() && scc.cert.is_some() {
            for &d in &scc.members {
                map.insert(d, idx);
            }
        }
    }
    map
}

fn index_shared_entries(dedup: &DeduplicatedSpecUnit) -> FastHashMap<FuncId, &SpecDedupEntry> {
    let mut map = FastHashMap::default();
    for entry in &dedup.table.shared_entries {
        if let Some(fid) = entry.zir_func {
            map.insert(fid, entry);
        }
    }
    map
}

fn comp_merged_clones(
    comp: &[FuncId],
    shared_by_fid: &FastHashMap<FuncId, &SpecDedupEntry>,
) -> Vec<usize> {
    comp.iter()
        .filter_map(|fid| shared_by_fid.get(fid))
        .flat_map(|e| e.merged_clones.iter().map(|&ci| ci as usize))
        .collect()
}

pub(crate) fn walk_direct_callees(
    module: &ZirModule,
    root: RegionId,
    mut visit: impl FnMut(FuncId),
) {
    walk_region_nodes(module, root, |kind| {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(dst),
        } = kind
        {
            visit(dst);
        }
        true
    });
}

fn walk_region_nodes(module: &ZirModule, root: RegionId, mut visit: impl FnMut(NodeKind) -> bool) {
    let mut rstack = vec![root];
    while let Some(rid) = rstack.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    if !visit(node.kind) {
                        return;
                    }
                    match node.kind {
                        NodeKind::Gamma { branches } => {
                            rstack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]))
                        }
                        NodeKind::ParBool { branches, .. } => rstack
                            .extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[])),
                        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => {
                            rstack.push(body);
                        }
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            rstack.push(body);
                            for arm in module.else_arms(arms).unwrap_or(&[]) {
                                rstack.push(arm.handler);
                            }
                            if let Some(d) = default_arm {
                                rstack.push(d);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
}

fn find_recursive_spec_sccs(module: &ZirModule, base_count: usize) -> Vec<Vec<FuncId>> {
    let n = module.funcs.len();
    let mut gb = DiGraphBuilder::with_nodes(n);
    let mut has_self = vec![false; n];
    for (fid, func) in module.funcs.iter_enumerated() {
        let src = fid.index();
        walk_direct_callees(module, func.body, |dst| {
            if dst.index() < n {
                if dst.index() == src {
                    has_self[src] = true;
                }
                gb.add_edge(DsNodeId(fid.0), DsNodeId(dst.0));
            }
        });
    }
    let mut out = Vec::new();
    for comp in tarjan_scc(&gb.build()).components {
        if (comp.len() > 1 || has_self[comp[0].index()])
            && comp.iter().any(|nid| nid.index() >= base_count)
        {
            let mut fids: Vec<FuncId> = comp.into_iter().map(|nid| FuncId(nid.0)).collect();
            fids.sort_unstable_by_key(|f| f.0);
            out.push(fids);
        }
    }
    out
}

fn seed_verified_callees(
    func_ids: &DenseMap<DefId, FuncId>,
    rec_effects: &RecEffectsTable,
    interner: &Interner,
) -> VerifiedCalleeContext {
    let mut ctx = VerifiedCalleeContext::new();
    for scc in &rec_effects.sccs {
        let Some(rep) = &scc.report else {
            continue;
        };
        let info = VerifiedCalleeInfo {
            is_proved_total: rep.verified_always_ends,
            static_bytes: rep.verified_static_bytes,
        };
        for &def_id in &scc.members {
            if let Some(&fid) = func_ids.get(def_id) {
                ctx.insert_func(fid, info);
            }
            if let Some(eff) = rec_effects.defs.get(&def_id)
                && let Some(name) = interner.resolve(eff.name)
            {
                ctx.insert_name(name, info);
            }
        }
    }
    ctx
}

#[cfg(test)]
mod tests {
    use zed_check::effects::{ExternalEffects, FactSummary};
    use zed_hash::Digest;
    use zed_span::Span;
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};

    use crate::dag::CompileNodeId;
    use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};

    use super::*;

    #[test]
    fn walk_else_default_propagate_fuel_and_corrupt_zir_fail_closed() {
        let mut interner = Interner::new();
        let (sp, int_f) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
        let (atom_f, ps) = (
            EdgeFact::typed(ZirType::Atom(None)),
            [ParamSpec::new(int_f.clone())],
        );
        let one = std::slice::from_ref(&int_f);
        let mut b = ModuleBuilder::new();
        if let Ok((f0, b0, p0)) = b.begin_function(interner.intern("f0"), &ps, true, sp)
            && let Ok((f1, b1, p1)) = b.begin_function(interner.intern("f1"), &ps, false, sp)
            && let Ok((eb, _)) = b.create_region(RegionKind::ElseBody, &[])
            && let Ok((_, c0)) =
                b.emit_const(eb, ConstVal::Int(zed_num::Int::zero()), int_f.clone(), sp)
            && b.set_region_results(eb, &[c0]).is_ok()
            && let Ok((ed, _)) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f)])
            && let Ok((_, rec)) = b.emit_apply(ed, ApplyTarget::Direct(f1), &[p0[0]], one, sp)
            && b.set_region_results(ed, &rec).is_ok()
            && let Ok((_, eo)) = b.emit_else_handle(b0, eb, &[], Some(ed), &[], one, sp)
            && b.set_region_results(b0, &eo).is_ok()
            && let Ok((_, o1)) = b.emit_apply(b1, ApplyTarget::Indirect, &[p1[0]], one, sp)
            && let Ok((_, o2)) =
                b.emit_prim(b1, PrimOp::SeqSort, &[o1[0], p1[0]], int_f.clone(), sp)
            && let Ok((_, o3)) = b.emit_apply(b1, ApplyTarget::Direct(f1), &[o2], one, sp)
            && b.set_region_results(b1, &o3).is_ok()
        {
            let mut m = b.finish();
            let mut seen = Vec::new();
            walk_direct_callees(&m, b0, |dst| seen.push(dst));
            assert_eq!(seen, vec![f1]);
            let mut prot = FastHashSet::default();
            assert!(propagate_fuel_protected_bases(
                &m,
                &[f0, FuncId(99)],
                &mut prot
            ));
            assert!(prot.contains(&f1) && region_has_fuel_sensitive_op(&m, b1));
            if let Some(func) = m.funcs.get_mut(f0) {
                func.body = RegionId(99);
            }
            let entry = SpecDedupEntry {
                id: CanonicalSpecId::Shared(0),
                hash: CanonicalSpecHash(Digest::ZERO),
                fact_digest: Digest::ZERO,
                source_def: DefId(0),
                zir_func: Some(f1),
                surviving_params: vec![0],
                effects: ExternalEffects::PURE,
                facts: FactSummary::empty(),
                is_cryptosafe: false,
                is_sanitizer: false,
                merged_keys: Vec::new(),
                merged_clones: vec![7],
            };
            let mut dedup = DeduplicatedSpecUnit::default();
            dedup.table.shared_entries.push(entry);
            let mut fx = RecEffectsTable::default();
            fx.sccs.push(VerifiedSccEffects {
                scc_id: 0,
                dag_node: CompileNodeId(0),
                members: vec![DefId(0)],
                cert: None,
                encoded_cert: None,
                report: None,
                verify_error: None,
            });
            let bad =
                certify_specialized_rec_sccs(&DenseMap::new(), 1, &dedup, &m, &mut fx, &interner);
            assert_eq!(bad, vec![7]);
        }
    }
}
