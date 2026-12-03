//! Multi-unit symbol mangling and type-directed zero-argument UFCS vs record
//! field disambiguation during workspace linking (`R2-04`).

use std::collections::{BTreeMap, BTreeSet};

use zed_check::{check_module_source, lower_type_to_edge_fact};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefId, DefKind, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, OverloadSetId,
    Resolution, ResolvedWorkspace, UnitId, Visibility, load_embedded_prelude,
};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId};
use zed_zir::ZirType;

use crate::prelude::{PRELUDE_MANGLE_PREFIX, prepare_source_with_prelude};
use crate::unit_link_map::{LinkedSpanMap, apply_edits_tracked, record_unit_segments};
use crate::unit_link_shims::OverloadShimRegistry;
use crate::workspace_fs::find_ident_offset;
use crate::workspace_loader::{LoadedUnit, LoadedWorkspace};

/// Shared read-only context threaded through multi-unit AST edit collection.
pub(crate) struct LinkCtx<'a> {
    pub(crate) resolved: &'a ResolvedWorkspace,
    pub(crate) mangled: &'a BTreeMap<DefId, String>,
    pub(crate) unary_mangled: &'a FastHashSet<DefId>,
    pub(crate) interner: &'a Interner,
    pub(crate) graph: &'a zed_resolve::UnitGraph,
}

/// Builds `DefId -> mangled_name` for non-entry units with disjoint `pub_`/`loc_` tags.
pub(crate) fn build_mangle_table(
    entry_unit: UnitId,
    resolved: &ResolvedWorkspace,
    interner: &Interner,
) -> (BTreeMap<DefId, String>, BTreeSet<String>) {
    let (mut vals, mut types) = (FastHashSet::default(), FastHashSet::default());
    let (mut seen, mut used_fast, mut used_ov) = (
        FastHashSet::default(),
        FastHashSet::default(),
        BTreeSet::new(),
    );
    for (_, info) in resolved.defs.iter_enumerated() {
        if seen.insert(info.name) {
            let raw = interner.resolve_or_empty(info.name);
            if raw.starts_with("__zed_") {
                used_ov.insert(raw.to_owned());
            }
            used_fast.insert(raw.to_owned());
        }
        if info.is_top && info.unit == entry_unit {
            match info.kind {
                DefKind::Value | DefKind::Func => _ = vals.insert(info.name),
                DefKind::Type | DefKind::Struct => _ = types.insert(info.name),
                _ => {}
            }
        }
    }
    let (mut table, mut group_mangled): (BTreeMap<_, _>, FastHashMap<_, String>) =
        (BTreeMap::new(), FastHashMap::default());
    for (def_id, info) in resolved.defs.iter_enumerated() {
        let pub_m =
            matches!(info.kind, DefKind::Method { .. }) && info.visibility == Visibility::Public;
        if !info.is_top || info.unit == entry_unit || pub_m {
            continue;
        }
        let raw = interner.resolve_or_empty(info.name);
        if let DefKind::Prelude { is_func } = info.kind {
            let shadowed = if is_func {
                vals.contains(&info.name)
            } else {
                types.contains(&info.name)
                    || (EMBEDDED_PRELUDE_STRUCT_NAMES.binary_search(&raw).is_ok()
                        && vals.contains(&info.name))
            };
            if shadowed && EMBEDDED_PRELUDE_EXPORT_NAMES.binary_search(&raw).is_ok() {
                let m = format!("{PRELUDE_MANGLE_PREFIX}{raw}");
                used_fast.insert(m.clone());
                table.insert(def_id, m);
            }
            continue;
        }
        let gk = (info.unit, info.visibility, info.name);
        if let Some(existing) = group_mangled.get(&gk) {
            table.insert(def_id, existing.clone());
            continue;
        }
        let vis = if info.visibility == Visibility::Public {
            "pub_"
        } else {
            "loc_"
        };
        let (mut cand, mut salt) = (format!("__zed_u{}_{vis}{raw}", info.unit.0), 0usize);
        while !used_fast.insert(cand.clone()) {
            salt += 1;
            cand = format!("__zed_u{}_{vis}s{salt}_{raw}", info.unit.0);
        }
        group_mangled.insert(gk, cand.clone());
        table.insert(def_id, cand);
    }
    (table, used_ov)
}

fn unary_callable_decl(
    arena: &AstArena,
    mut id: DeclId,
    exported_only: bool,
) -> Option<(DeclId, SymId)> {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    if let Some(
        Decl::Function {
            local,
            name,
            params,
            ..
        }
        | Decl::Method {
            local,
            name,
            params,
            ..
        },
    ) = arena.decl(id)
    {
        return ((!exported_only || !*local)
            && !params.is_empty()
            && params[1..].iter().all(|p| p.default.is_some()))
        .then_some((id, *name));
    }
    None
}

/// Collects mangled `DefId`s invocable as zero-argument UFCS callables.
pub(crate) fn collect_unary_mangled_defs(
    units: &[LoadedUnit],
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
    interner: &Interner,
) -> FastHashSet<DefId> {
    let mut unary = FastHashSet::default();
    for unit in units {
        let Some(unit_res) = resolved.units.get(unit.id) else {
            continue;
        };
        for &raw_id in &unit.parsed.top_decls {
            if let Some((id, _)) = unary_callable_decl(&unit.parsed.arena, raw_id, false)
                && let Some(def_id) = unit_res.decl_def(id)
                && mangled.contains_key(&def_id)
            {
                unary.insert(def_id);
            }
        }
    }
    let is_prel = |id| {
        resolved
            .defs
            .get(id)
            .filter(|i| matches!(i.kind, DefKind::Prelude { is_func: true }))
    };
    if mangled.keys().any(|&id| is_prel(id).is_some()) {
        let mut pi = Interner::new();
        let loaded = load_embedded_prelude(&mut pi, 0);
        let mut prelude_unary = FastHashSet::default();
        for u in &loaded.units {
            for &id in &u.parsed.top_decls {
                if let Some((_, sym)) = unary_callable_decl(&u.parsed.arena, id, true) {
                    prelude_unary.insert(pi.resolve_or_empty(sym).to_owned());
                }
            }
        }
        unary.extend(mangled.keys().copied().filter(|&id| {
            is_prel(id).is_some_and(|i| prelude_unary.contains(interner.resolve_or_empty(i.name)))
        }));
    }
    unary
}

pub(crate) fn resolution_has_unary_def(
    res: &Resolution,
    resolved: &ResolvedWorkspace,
    unary_defs: &FastHashSet<DefId>,
) -> bool {
    matches!(res, Resolution::Ufcs { candidates, .. }
        if resolved.overload_candidates(*candidates).iter().any(|d| unary_defs.contains(d)))
}

pub(crate) fn find_member_ident_span(
    source: &str,
    arena: &AstArena,
    receiver: ExprId,
    expr_end: usize,
    member: SymId,
    interner: &Interner,
) -> Option<(usize, usize)> {
    let r_end = arena.expr_span(receiver)?.end.as_usize();
    let tail = source.get(r_end..expr_end)?;
    let dot_rel = tail.find('.')?;
    let orig = interner.resolve_or_empty(member);
    let start = r_end + dot_rel + 1 + find_ident_offset(&tail[dot_rel + 1..], orig)?;
    Some((start, start + orig.len()))
}

pub(crate) fn decl_header_parts(
    arena: &AstArena,
    id: DeclId,
    interner: &Interner,
) -> Option<(&'static str, String)> {
    let (kw, sym) = match arena.decl(id)? {
        Decl::Function { name, .. } | Decl::Signature { name, .. } => ("", *name),
        Decl::Bind { targets, .. } => match targets.first()? {
            BindTarget::Name(sym) => ("", *sym),
            BindTarget::Wild => return None,
        },
        Decl::Struct { name, .. } => ("struct ", *name),
        Decl::TypeAlias { name, .. } => ("type ", *name),
        _ => return None,
    };
    Some((kw, interner.resolve_or_empty(sym).to_owned()))
}

pub(crate) fn resolve_mangled_target(
    res: &Resolution,
    resolved: &ResolvedWorkspace,
    mangled: &BTreeMap<DefId, String>,
) -> Option<String> {
    match res {
        Resolution::Single(def_id) => mangled.get(def_id).cloned(),
        Resolution::Overload(set_id)
        | Resolution::Ufcs {
            candidates: set_id, ..
        } => {
            let set = resolved.overloads.get(*set_id)?;
            let first = mangled.get(set.candidates.first()?)?;
            set.candidates
                .iter()
                .all(|d| mangled.get(d) == Some(first))
                .then(|| first.clone())
        }
        Resolution::UnitQual(_) | Resolution::Error => None,
    }
}

type ChainKey = (u32, usize);

/// Workspace-wide memo cache for top-level candidate-chain resolution.
#[derive(Default)]
pub(crate) struct ChainResolveCache {
    chain_has_top: FastHashMap<ChainKey, bool>,
    resolved_key: FastHashMap<(SymId, ChainKey, Option<ChainKey>), Option<String>>,
}

fn is_linkable_top_def(def_id: DefId, ctx: &LinkCtx<'_>) -> bool {
    ctx.resolved.defs.get(def_id).is_none_or(|info| {
        info.is_top
            && !(matches!(info.kind, DefKind::Prelude { is_func: true })
                && !ctx.mangled.contains_key(&def_id)
                && EMBEDDED_PRELUDE_EXPORT_NAMES
                    .binary_search(&ctx.interner.resolve_or_empty(info.name))
                    .is_err())
    })
}

impl ChainResolveCache {
    fn has_top(&mut self, ctx: &LinkCtx<'_>, cid: u32, slice: &[DefId]) -> bool {
        *self
            .chain_has_top
            .entry((cid, slice.len()))
            .or_insert_with(|| slice.iter().any(|&d| is_linkable_top_def(d, ctx)))
    }

    fn resolve_set(
        &mut self,
        orig_sym: SymId,
        set_id: OverloadSetId,
        ctx: &LinkCtx<'_>,
        shims: &mut OverloadShimRegistry,
        used_names: &mut BTreeSet<String>,
    ) -> Option<String> {
        let ((c1, s1), opt_c2) = ctx.resolved.overloads.entry_chains(set_id)?;
        let k1 = self.has_top(ctx, c1, s1).then_some((c1, s1.len()));
        let k2 = opt_c2.and_then(|(c2, s2)| self.has_top(ctx, c2, s2).then_some((c2, s2.len())));
        let cache_key = match (k1, k2) {
            (None, None) => return None,
            (Some(a), None) | (None, Some(a)) => (orig_sym, a, None),
            (Some(a), Some(b)) => (orig_sym, a.min(b), Some(a.max(b))),
        };
        if let Some(cached) = self.resolved_key.get(&cache_key) {
            return cached.clone();
        }
        let top_cands: Vec<DefId> = ctx
            .resolved
            .overload_candidates(set_id)
            .iter()
            .copied()
            .filter(|&d| is_linkable_top_def(d, ctx))
            .collect();
        let target = if !top_cands.iter().any(|d| ctx.mangled.contains_key(d)) {
            None
        } else if let Some(first) = ctx.mangled.get(&top_cands[0])
            && top_cands.iter().all(|d| ctx.mangled.get(d) == Some(first))
        {
            Some(first.clone())
        } else {
            Some(shims.intern(
                ctx.interner.resolve_or_empty(orig_sym),
                &top_cands,
                used_names,
            ))
        };
        self.resolved_key.insert(cache_key, target.clone());
        target
    }
}

pub(crate) fn resolve_mangled_or_shim(
    res: &Resolution,
    ctx: &LinkCtx<'_>,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
) -> Option<String> {
    let mut cache = ChainResolveCache::default();
    resolve_mangled_or_shim_cached(res, ctx, shims, used_names, &mut cache)
}

pub(crate) fn resolve_mangled_or_shim_cached(
    res: &Resolution,
    ctx: &LinkCtx<'_>,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
    cache: &mut ChainResolveCache,
) -> Option<String> {
    if ctx.mangled.is_empty() {
        return None;
    }
    let (sym, set_id) = match res {
        Resolution::Single(def_id) => return ctx.mangled.get(def_id).cloned(),
        Resolution::Overload(set_id) => (ctx.resolved.overloads.get(*set_id)?.name, *set_id),
        Resolution::Ufcs {
            method_name,
            candidates,
        } => (*method_name, *candidates),
        Resolution::UnitQual(_) | Resolution::Error => return None,
    };
    cache.resolve_set(sym, set_id, ctx, shims, used_names)
}

pub(crate) struct FieldUfcsCandidate {
    pub(crate) unit_idx: usize,
    pub(crate) expr_end: usize,
    pub(crate) ident_start: usize,
    pub(crate) ident_end: usize,
    pub(crate) orig: String,
    pub(crate) target: String,
}

pub(crate) struct UnitDraftSpec<'a> {
    pub(crate) unit_id: UnitId,
    pub(crate) file_id: FileId,
    pub(crate) source: &'a str,
    pub(crate) base_edits: Vec<(usize, usize, String)>,
}

/// Disambiguates [`FieldUfcsCandidate`] sites to exact monotone fixed-point.
pub(crate) fn resolve_field_ufcs_rewrites(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    units: &[UnitDraftSpec<'_>],
    candidates: &[FieldUfcsCandidate],
    shims: &OverloadShimRegistry,
    use_embedded_prelude: bool,
) -> (String, LinkedSpanMap) {
    let (mut by_unit, mut is_ufcs) = (vec![Vec::new(); units.len()], vec![true; candidates.len()]);
    for (ci, c) in candidates.iter().enumerate() {
        by_unit[c.unit_idx].push(ci);
    }
    let mut seen_states = BTreeSet::from([is_ufcs.clone()]);
    loop {
        let (draft, cand_ends, span_map) =
            assemble_draft_mapped(ws, ctx, units, &by_unit, candidates, &is_ufcs, shims);
        let prep = prepare_source_with_prelude(&draft, use_embedded_prelude);
        let mut interner = Interner::new();
        let (parsed, _, typed) =
            check_module_source(FileId(0), prep.source.as_ref(), &mut interner);
        let (mut field_recv_by_end, count) = (
            FastHashMap::default(),
            u32::try_from(parsed.arena.expr_count()).unwrap_or(u32::MAX),
        );
        for raw in 0..count {
            let eid = ExprId(raw);
            if let Some(Expr::Field { receiver, .. }) = parsed.arena.expr(eid)
                && let Some(sp) = parsed
                    .arena
                    .expr_span(eid)
                    .filter(|s| s.end.as_usize() <= draft.len())
            {
                field_recv_by_end.insert(sp.end.as_usize(), *receiver);
            }
        }
        let mut changed = false;
        for (ci, c) in candidates.iter().enumerate() {
            if let Some(&eid) = field_recv_by_end.get(&cand_ends[ci])
                && let Some(ty) = typed.expr_type(eid).filter(|&t| t != typed.arena.never)
            {
                let next = !zir_type_has_field(
                    &lower_type_to_edge_fact(&typed.arena, ty).ty,
                    interner.intern(&c.orig),
                );
                changed |= std::mem::replace(&mut is_ufcs[ci], next) != next;
            }
        }
        if !changed || !seen_states.insert(is_ufcs.clone()) {
            return (draft, span_map);
        }
    }
}

fn zir_type_has_field(root: &ZirType, field: SymId) -> bool {
    let (mut stack, mut saw_non_atom) = (vec![root], false);
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(_) => {}
            ZirType::Union(members) => stack.extend(members.iter()),
            ZirType::Record(fields) if fields.iter().any(|(sym, _)| *sym == field) => {
                saw_non_atom = true;
            }
            _ => return false,
        }
    }
    saw_non_atom
}

pub(crate) fn assemble_draft_mapped(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    units: &[UnitDraftSpec<'_>],
    by_unit: &[Vec<usize>],
    candidates: &[FieldUfcsCandidate],
    is_ufcs: &[bool],
    shims: &OverloadShimRegistry,
) -> (String, Vec<usize>, LinkedSpanMap) {
    let (mut out, mut mapped_ends) = (
        String::with_capacity(units.iter().map(|u| u.source.len() + 4).sum()),
        vec![0usize; candidates.len()],
    );
    let (mut span_map, mut unit_rewrites) = (LinkedSpanMap::new(), BTreeMap::new());
    for (uidx, spec) in units.iter().enumerate() {
        let unit_cands = by_unit.get(uidx).map_or(&[][..], Vec::as_slice);
        let mut edits = spec.base_edits.clone();
        let mut probe_pos = Vec::with_capacity(unit_cands.len());
        for &ci in unit_cands {
            let c = &candidates[ci];
            if is_ufcs[ci] {
                edits.push((c.ident_start, c.ident_end, c.target.clone()));
            }
            probe_pos.push(c.expr_end);
        }
        let (rewritten, unit_mapped, runs) = apply_edits_tracked(spec.source, edits, &probe_pos);
        let leading = rewritten.len().saturating_sub(rewritten.trim_start().len());
        let trimmed = rewritten.trim();
        if !trimmed.is_empty() {
            if !out.is_empty() {
                out.push_str("\n\n");
            }
            let base = out.len();
            out.push_str(trimmed);
            record_unit_segments(
                &runs,
                spec.file_id,
                leading,
                trimmed.len(),
                base,
                &mut span_map,
            );
            for (&ci, pos) in unit_cands.iter().zip(unit_mapped) {
                mapped_ends[ci] = base.saturating_add(pos.saturating_sub(leading));
            }
        }
        if !shims.is_empty() {
            unit_rewrites.insert(spec.unit_id, (rewritten, runs));
        }
    }
    let shim_code = shims.emit_shims(ws, ctx.resolved, ctx.mangled, &unit_rewrites);
    if !shim_code.trim().is_empty() {
        if !out.is_empty() {
            out.push_str("\n\n");
        }
        out.push_str(shim_code.trim());
    }
    out.push('\n');
    (out, mapped_ends, span_map)
}
