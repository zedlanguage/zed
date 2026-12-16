//! SCC-ordered alpha-normalized hashing for top-level `local` declarations
//! backing [`crate::export_hash`].
//!
//! Mutually recursive `local` SCCs are canonicalized without any dependence on
//! source declaration order or raw `DeclId`s:
//! 1. Iterated 1-WL color refinement runs until partition stabilization (with
//!    ties retaining equal color rather than breaking by `DeclId`).
//! 2. When 1-WL uniquely partitions the SCC (all asymmetric call graphs,
//!    including multi-hop rings and bipartite pairs), every member gets its
//!    canonical unique slot directly.
//! 3. When symmetric ties remain after 1-WL stabilizes, rooted first-visit AST
//!    traversal from each entry node assigns canonical slots `0..|SCC|` and
//!    hashes all SCC members in rooted slot order.

use std::collections::{BTreeMap, VecDeque};

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId};

use crate::export_hash::{LocalHashEnv, UnitHashContext, hash_decl_alpha};
use crate::export_hash_refs::{RefCollectEnv, collect_decl_referenced_syms};

struct SccHashCtx<'a> {
    local_syms: &'a [SymId],
    local_decls: &'a [Vec<(DeclId, usize)>],
    sym_to_idx: &'a FastHashMap<SymId, usize>,
    arena: &'a AstArena,
    interner: &'a StringInterner,
    uctx: &'a UnitHashContext,
}

/// Computes alpha-normalized digests for all top-level `local` declarations in
/// callee-first SCC topological order (`O(V + E)`).
pub(crate) fn compute_local_helper_hashes(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
    uctx: &UnitHashContext,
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

    let ref_env = RefCollectEnv {
        unit_aliases: &uctx.unit_aliases,
        top_non_local: &uctx.top_non_local,
        local_syms: &sym_to_idx,
        utf8_string_sym: interner.get("Utf8String"),
    };
    let mut builder = DiGraphBuilder::with_nodes(local_syms.len());
    let mut refs = Vec::new();
    for (u, decls) in local_decls.iter().enumerate() {
        refs.clear();
        for &(d, _) in decls {
            collect_decl_referenced_syms(arena, d, &ref_env, &mut refs);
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
    let ctx = SccHashCtx {
        local_syms: &local_syms,
        local_decls: &local_decls,
        sym_to_idx: &sym_to_idx,
        arena,
        interner,
        uctx,
    };
    let mut resolved: BTreeMap<SymId, Digest> = BTreeMap::new();
    for comp in &scc.components {
        hash_local_scc(comp, &ctx, &mut resolved);
    }
    resolved
}

/// Maximum SCC size using full rename-invariant 1-WL + rooted traversal.
/// Above this threshold (`RUST_STANDARDS.md §4`), SCC members receive fixed
/// canonical slots sorted by identifier name so hashing remains `O(n log n)`.
const MAX_CANON_SCC: usize = 16;

fn hash_local_scc(comp: &[NodeId], ctx: &SccHashCtx<'_>, resolved: &mut BTreeMap<SymId, Digest>) {
    if comp.len() == 1 {
        let u = comp[0].index();
        let sym = ctx.local_syms[u];
        let empty = BTreeMap::new();
        let env = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: &empty,
            unit_aliases: &ctx.uctx.unit_aliases,
            selective_imports: &ctx.uctx.selective_imports,
            top_non_local: &ctx.uctx.top_non_local,
        };
        let digest = hash_local_decl_group(ctx.arena, &ctx.local_decls[u], ctx.interner, &env);
        resolved.insert(sym, digest);
        return;
    }

    if comp.len() > MAX_CANON_SCC {
        let mut by_name: Vec<(&str, SymId)> = comp
            .iter()
            .map(|&n| {
                let sym = ctx.local_syms[n.index()];
                (ctx.interner.resolve_or_empty(sym), sym)
            })
            .collect();
        by_name.sort_unstable();
        let mut slots = BTreeMap::new();
        for (rank, &(_, sym)) in by_name.iter().enumerate() {
            slots.insert(sym, u32::try_from(rank).unwrap_or(u32::MAX));
        }
        finalize_unique_scc(comp, &slots, ctx, resolved);
        return;
    }

    // Stage 1: Iterated 1-WL color refinement until partition stabilization.
    let (slots, num_classes) = refine_scc_colors(comp, ctx, resolved);
    if num_classes == comp.len() {
        finalize_unique_scc(comp, &slots, ctx, resolved);
    } else {
        finalize_rooted_scc(comp, &slots, ctx, resolved);
    }
}

fn refine_scc_colors(
    comp: &[NodeId],
    ctx: &SccHashCtx<'_>,
    resolved: &BTreeMap<SymId, Digest>,
) -> (BTreeMap<SymId, u32>, usize) {
    let mut slots = BTreeMap::new();
    for &node in comp {
        slots.insert(ctx.local_syms[node.index()], 0u32);
    }
    let mut prev_classes = 0usize;
    loop {
        let mut ranked: Vec<(Digest, usize)> = comp
            .iter()
            .map(|&n| {
                let u = n.index();
                let env = LocalHashEnv {
                    resolved,
                    self_sym: Some(ctx.local_syms[u]),
                    scc_slots: &slots,
                    unit_aliases: &ctx.uctx.unit_aliases,
                    selective_imports: &ctx.uctx.selective_imports,
                    top_non_local: &ctx.uctx.top_non_local,
                };
                (
                    hash_local_decl_group(ctx.arena, &ctx.local_decls[u], ctx.interner, &env),
                    u,
                )
            })
            .collect();
        ranked.sort_by_key(|&(d, _)| d);

        let mut next_slots = BTreeMap::new();
        let mut rank_slot = 0u32;
        let mut num_classes = 0usize;
        for (pos, &(digest, u)) in ranked.iter().enumerate() {
            if pos == 0 || ranked[pos - 1].0 != digest {
                rank_slot = u32::try_from(pos).unwrap_or(u32::MAX);
                num_classes += 1;
            }
            next_slots.insert(ctx.local_syms[u], rank_slot);
        }
        slots = next_slots;
        if num_classes == comp.len() || num_classes <= prev_classes {
            return (slots, num_classes);
        }
        prev_classes = num_classes;
    }
}

fn finalize_unique_scc(
    comp: &[NodeId],
    canonical_slots: &BTreeMap<SymId, u32>,
    ctx: &SccHashCtx<'_>,
    resolved: &mut BTreeMap<SymId, Digest>,
) {
    let mut pass_final = Vec::with_capacity(comp.len());
    let mut sorted_members = Vec::with_capacity(comp.len());
    for &node in comp {
        let u = node.index();
        let sym = ctx.local_syms[u];
        let env = LocalHashEnv {
            resolved,
            self_sym: Some(sym),
            scc_slots: canonical_slots,
            unit_aliases: &ctx.uctx.unit_aliases,
            selective_imports: &ctx.uctx.selective_imports,
            top_non_local: &ctx.uctx.top_non_local,
        };
        let member_digest =
            hash_local_decl_group(ctx.arena, &ctx.local_decls[u], ctx.interner, &env);
        pass_final.push((sym, member_digest));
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

    for (sym, member_digest) in pass_final {
        let mut mem_h = Hasher::new(Domain::Ast);
        mem_h.write_tag(0xE4);
        mem_h.write_digest(component_digest);
        mem_h.write_digest(member_digest);
        resolved.insert(sym, mem_h.finish());
    }
}

fn finalize_rooted_scc(
    comp: &[NodeId],
    wl_slots: &BTreeMap<SymId, u32>,
    ctx: &SccHashCtx<'_>,
    resolved: &mut BTreeMap<SymId, Digest>,
) {
    let in_comp: FastHashSet<usize> = comp.iter().map(|n| n.index()).collect();
    let mut per_member = Vec::with_capacity(comp.len());
    for &root_node in comp {
        let root_u = root_node.index();
        let (order, rooted_slots) = rooted_scc_order(root_u, &in_comp, wl_slots, ctx, resolved);
        let mut h = Hasher::new(Domain::Ast);
        h.write_tag(0xE6);
        h.write_u64(u64::try_from(order.len()).unwrap_or(u64::MAX));
        for &u in &order {
            let env = LocalHashEnv {
                resolved,
                self_sym: Some(ctx.local_syms[u]),
                scc_slots: &rooted_slots,
                unit_aliases: &ctx.uctx.unit_aliases,
                selective_imports: &ctx.uctx.selective_imports,
                top_non_local: &ctx.uctx.top_non_local,
            };
            let d = hash_local_decl_group(ctx.arena, &ctx.local_decls[u], ctx.interner, &env);
            h.write_digest(d);
        }
        per_member.push((ctx.local_syms[root_u], h.finish()));
    }
    for (sym, digest) in per_member {
        resolved.insert(sym, digest);
    }
}

fn rooted_scc_order(
    root_u: usize,
    in_comp: &FastHashSet<usize>,
    wl_slots: &BTreeMap<SymId, u32>,
    ctx: &SccHashCtx<'_>,
    resolved: &BTreeMap<SymId, Digest>,
) -> (Vec<usize>, BTreeMap<SymId, u32>) {
    let mut rooted_slots = BTreeMap::new();
    let mut order = Vec::with_capacity(in_comp.len());
    let mut queue = VecDeque::new();
    rooted_slots.insert(ctx.local_syms[root_u], 0u32);
    order.push(root_u);
    queue.push_back(root_u);

    let ref_env = RefCollectEnv {
        unit_aliases: &ctx.uctx.unit_aliases,
        top_non_local: &ctx.uctx.top_non_local,
        local_syms: ctx.sym_to_idx,
        utf8_string_sym: ctx.interner.get("Utf8String"),
    };
    let mut refs = Vec::new();
    while let Some(u) = queue.pop_front() {
        refs.clear();
        let decls = &ctx.local_decls[u];
        if decls.len() <= 1 {
            for &(d, _) in decls {
                collect_decl_referenced_syms(ctx.arena, d, &ref_env, &mut refs);
            }
        } else {
            let env = LocalHashEnv {
                resolved,
                self_sym: Some(ctx.local_syms[u]),
                scc_slots: wl_slots,
                unit_aliases: &ctx.uctx.unit_aliases,
                selective_imports: &ctx.uctx.selective_imports,
                top_non_local: &ctx.uctx.top_non_local,
            };
            let mut ordered: Vec<(Digest, DeclId)> = decls
                .iter()
                .map(|&(d, idx)| {
                    (
                        hash_local_decl_entry(ctx.arena, d, idx, ctx.interner, &env),
                        d,
                    )
                })
                .collect();
            ordered.sort_by_key(|&(d, _)| d);
            for (_, d) in ordered {
                collect_decl_referenced_syms(ctx.arena, d, &ref_env, &mut refs);
            }
        }
        for &sym in &refs {
            if let Some(&v) = ctx.sym_to_idx.get(&sym)
                && in_comp.contains(&v)
                && !rooted_slots.contains_key(&sym)
            {
                let slot = u32::try_from(order.len()).unwrap_or(u32::MAX);
                rooted_slots.insert(sym, slot);
                order.push(v);
                queue.push_back(v);
            }
        }
    }
    (order, rooted_slots)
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

pub(crate) fn strip_annots(arena: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    id
}

pub(crate) fn is_local_decl(arena: &AstArena, id: DeclId) -> bool {
    matches!(
        arena.decl(id),
        Some(
            Decl::Function { local: true, .. }
                | Decl::Method { local: true, .. }
                | Decl::Struct { local: true, .. }
                | Decl::TypeAlias { local: true, .. }
                | Decl::Interface { local: true, .. }
                | Decl::Law { local: true, .. }
                | Decl::Proof { local: true, .. }
                | Decl::Bind { local: true, .. }
                | Decl::IndexedDef { local: true, .. }
                | Decl::Signature { local: true, .. }
        )
    )
}

pub(crate) fn is_non_export_decl(arena: &AstArena, id: DeclId) -> bool {
    matches!(
        arena.decl(id),
        Some(
            Decl::Import { .. }
                | Decl::Push { .. }
                | Decl::UnitAnnot(_)
                | Decl::Expr(_)
                | Decl::Error
        )
    )
}

pub(crate) fn decl_bound_syms(arena: &AstArena, id: DeclId) -> Vec<(SymId, usize)> {
    match arena.decl(id) {
        Some(
            Decl::Function { name, .. }
            | Decl::Method { name, .. }
            | Decl::Struct { name, .. }
            | Decl::TypeAlias { name, .. }
            | Decl::Interface { name, .. }
            | Decl::Law { name, .. }
            | Decl::Proof {
                name: Some(name), ..
            }
            | Decl::IndexedDef { name, .. }
            | Decl::Signature { name, .. },
        ) => vec![(*name, 0)],
        Some(Decl::Bind { targets, .. }) => targets
            .iter()
            .enumerate()
            .filter_map(|(idx, t)| match t {
                BindTarget::Name(s) => Some((*s, idx)),
                BindTarget::Wild => None,
            })
            .collect(),
        _ => Vec::new(),
    }
}

pub(crate) fn export_decl_kind(arena: &AstArena, id: DeclId) -> Option<&'static str> {
    match arena.decl(id) {
        Some(Decl::Function { .. }) => Some("func"),
        Some(Decl::Method { .. }) => Some("method"),
        Some(Decl::Struct { .. }) => Some("struct"),
        Some(Decl::TypeAlias { .. }) => Some("type"),
        Some(Decl::Interface { .. }) => Some("interface"),
        Some(Decl::Law { .. }) => Some("law"),
        Some(Decl::Proof { .. }) => Some("proof"),
        Some(Decl::Bind { .. } | Decl::IndexedDef { .. }) => Some("value"),
        Some(Decl::Signature { .. }) => Some("sig"),
        _ => None,
    }
}
