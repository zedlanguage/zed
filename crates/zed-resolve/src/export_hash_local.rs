//! SCC-ordered alpha-normalized hashing for top-level `local` declarations
//! backing [`crate::export_hash`].

use std::collections::BTreeMap;

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId};

use crate::export_hash::{
    LocalHashEnv, decl_bound_syms, hash_decl_alpha, is_local_decl, strip_annots,
};
use crate::export_hash_refs::collect_decl_referenced_syms;

/// Computes alpha-normalized digests for all top-level `local` declarations in
/// callee-first SCC topological order (`O(V + E)`), keeping arbitrary multi-hop
/// and mutually recursive local helper chains invariant to renaming while
/// binding every peer body into every SCC member's digest.
pub(crate) fn compute_local_helper_hashes(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> BTreeMap<SymId, Digest> {
    let mut sym_to_idx: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut local_syms: Vec<SymId> = Vec::new();
    let mut local_decls: Vec<Vec<(DeclId, usize)>> = Vec::new();

    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        if !is_local_decl(arena, inner) {
            continue;
        }
        for (sym, target_idx) in decl_bound_syms(arena, inner) {
            let idx = if let Some(&existing) = sym_to_idx.get(&sym) {
                existing
            } else {
                let next = local_syms.len();
                sym_to_idx.insert(sym, next);
                local_syms.push(sym);
                local_decls.push(Vec::new());
                next
            };
            local_decls[idx].push((raw_id, target_idx));
        }
    }
    if local_syms.is_empty() {
        return BTreeMap::new();
    }

    let mut builder = DiGraphBuilder::with_nodes(local_syms.len());
    let mut refs = Vec::new();
    for (u, decls) in local_decls.iter().enumerate() {
        refs.clear();
        for &(d, _) in decls {
            collect_decl_referenced_syms(arena, d, &mut refs);
        }
        for &sym in &refs {
            if let Some(&v) = sym_to_idx.get(&sym)
                && v != u
            {
                builder.add_edge(
                    NodeId(u32::try_from(u).unwrap_or(u32::MAX)),
                    NodeId(u32::try_from(v).unwrap_or(u32::MAX)),
                );
            }
        }
    }

    let scc = tarjan_scc(&builder.build());
    let mut resolved: BTreeMap<SymId, Digest> = BTreeMap::new();
    for comp in &scc.components {
        hash_local_scc(
            comp,
            &local_syms,
            &local_decls,
            arena,
            interner,
            &mut resolved,
        );
    }
    resolved
}

fn hash_local_scc(
    comp: &[NodeId],
    local_syms: &[SymId],
    local_decls: &[Vec<(DeclId, usize)>],
    arena: &AstArena,
    interner: &StringInterner,
    resolved: &mut BTreeMap<SymId, Digest>,
) {
    if comp.len() == 1 {
        let u = comp[0].index();
        let sym = local_syms[u];
        let empty = BTreeMap::new();
        let env = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: &empty,
        };
        let digest = hash_local_decl_group(arena, &local_decls[u], interner, &env);
        resolved.insert(sym, digest);
        return;
    }

    // Mutually recursive local SCC:
    // Pass 1 marks self distinctly and anonymizes peer SCC refs to slot 0,
    // sorting by pass-1 digest to assign tie-preserving canonical ranks.
    // Pass 2 hashes each member with canonical peer slots, commits all sorted
    // pass-2 member digests into a shared `component_digest`, and stores
    // `hash(component_digest, member_digest)` per member so editing ANY peer
    // body always updates every member's digest and callers' `@hash`.
    let mut anon_slots = BTreeMap::new();
    for &node in comp {
        anon_slots.insert(local_syms[node.index()], 0u32);
    }
    let mut ranked: Vec<(Digest, usize)> = comp
        .iter()
        .map(|&n| {
            let u = n.index();
            let env1 = LocalHashEnv {
                resolved,
                self_sym: Some(local_syms[u]),
                scc_slots: &anon_slots,
            };
            (
                hash_local_decl_group(arena, &local_decls[u], interner, &env1),
                u,
            )
        })
        .collect();
    ranked.sort_by_key(|&(d, _)| d);

    let mut canonical_slots = BTreeMap::new();
    let mut rank_slot = 0u32;
    for (pos, &(digest, u)) in ranked.iter().enumerate() {
        if pos > 0 && ranked[pos - 1].0 != digest {
            rank_slot = u32::try_from(pos).unwrap_or(u32::MAX);
        }
        canonical_slots.insert(local_syms[u], rank_slot);
    }
    finalize_scc_digests(
        &ranked,
        &canonical_slots,
        local_syms,
        local_decls,
        arena,
        interner,
        resolved,
    );
}

fn finalize_scc_digests(
    ranked: &[(Digest, usize)],
    canonical_slots: &BTreeMap<SymId, u32>,
    local_syms: &[SymId],
    local_decls: &[Vec<(DeclId, usize)>],
    arena: &AstArena,
    interner: &StringInterner,
    resolved: &mut BTreeMap<SymId, Digest>,
) {
    let mut pass2 = Vec::with_capacity(ranked.len());
    let mut sorted_members = Vec::with_capacity(ranked.len());
    for &(_, u) in ranked {
        let sym = local_syms[u];
        let env2 = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: canonical_slots,
        };
        let member_digest = hash_local_decl_group(arena, &local_decls[u], interner, &env2);
        pass2.push((sym, member_digest));
        sorted_members.push(member_digest);
    }
    sorted_members.sort();

    let mut comp_h = Hasher::new(Domain::Ast);
    comp_h.write_tag(0xE3);
    comp_h.write_u64(u64::try_from(sorted_members.len()).unwrap_or(u64::MAX));
    for d in &sorted_members {
        comp_h.write_digest(*d);
    }
    let component_digest = comp_h.finish();

    for (sym, member_digest) in pass2 {
        let mut mem_h = Hasher::new(Domain::Ast);
        mem_h.write_tag(0xE4);
        mem_h.write_digest(component_digest);
        mem_h.write_digest(member_digest);
        resolved.insert(sym, mem_h.finish());
    }
}

fn hash_local_decl_group(
    arena: &AstArena,
    decls: &[(DeclId, usize)],
    interner: &StringInterner,
    env: &LocalHashEnv<'_>,
) -> Digest {
    if decls.len() == 1 {
        let (decl_id, target_idx) = decls[0];
        return hash_local_decl_entry(arena, decl_id, target_idx, interner, env);
    }
    let mut parts: Vec<Digest> = decls
        .iter()
        .map(|&(d, idx)| hash_local_decl_entry(arena, d, idx, interner, env))
        .collect();
    parts.sort();
    let mut h = Hasher::new(Domain::Ast);
    h.write_tag(0xE2);
    h.write_u64(u64::try_from(parts.len()).unwrap_or(u64::MAX));
    for d in parts {
        h.write_digest(d);
    }
    h.finish()
}

fn hash_local_decl_entry(
    arena: &AstArena,
    decl_id: DeclId,
    target_idx: usize,
    interner: &StringInterner,
    env: &LocalHashEnv<'_>,
) -> Digest {
    let base = hash_decl_alpha(arena, decl_id, interner, env, false);
    let inner = strip_annots(arena, decl_id);
    if matches!(arena.decl(inner), Some(Decl::Bind { targets, .. }) if targets.len() > 1) {
        let mut h = Hasher::new(Domain::Ast);
        h.write_tag(0xE5);
        h.write_digest(base);
        h.write_u64(u64::try_from(target_idx).unwrap_or(u64::MAX));
        h.finish()
    } else {
        base
    }
}
