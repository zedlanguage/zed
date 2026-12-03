//! Multi-unit symbol mangling helpers and `O(n log n)` type-directed
//! disambiguation for zero-argument UFCS (`recv.fn`) vs genuine structural
//! record field access (`recv.field`) during workspace linking (`R2-04`).
//!
//! Only executes when at least one `Expr::Field` in a multi-unit workspace
//! matches a mangled unary callable; workspaces without such sites take the
//! zero-cost single-pass linker fast path.

use std::collections::{BTreeMap, BTreeSet};

use zed_check::{check_module_source, lower_type_to_edge_fact};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefId, DefKind, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, Resolution,
    ResolvedWorkspace, UnitId, Visibility, load_embedded_prelude,
};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId};
use zed_zir::ZirType;

use crate::prelude::{PRELUDE_MANGLE_PREFIX, prepare_source_with_prelude};
use crate::unit_link_map::{AppliedRun, LinkedSpanMap, apply_edits_tracked, record_unit_segments};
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

/// Builds the deterministic `DefId -> mangled_name` table for all non-entry
/// units, keeping value and type shadow namespaces strictly separate and using
/// mandatory disjoint visibility tags (`pub_` vs `loc_`).
pub(crate) fn build_mangle_table(
    entry_unit: UnitId,
    resolved: &ResolvedWorkspace,
    interner: &Interner,
) -> (BTreeMap<DefId, String>, BTreeSet<String>) {
    let mut entry_top_vals = BTreeSet::new();
    let mut entry_top_types = BTreeSet::new();
    let mut used_names = BTreeSet::new();
    for (_, info) in resolved.defs.iter_enumerated() {
        used_names.insert(interner.resolve_or_empty(info.name).to_owned());
        if info.is_top && info.unit == entry_unit {
            match info.kind {
                DefKind::Value | DefKind::Func => {
                    entry_top_vals.insert(info.name);
                }
                DefKind::Type | DefKind::Struct => {
                    entry_top_types.insert(info.name);
                }
                _ => {}
            }
        }
    }
    let mut table = BTreeMap::new();
    let mut group_mangled: BTreeMap<(UnitId, Visibility, SymId), String> = BTreeMap::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if !info.is_top || info.unit == entry_unit {
            continue;
        }
        if matches!(info.kind, DefKind::Method { .. }) && info.visibility == Visibility::Public {
            continue;
        }
        let raw_name = interner.resolve_or_empty(info.name);
        if let DefKind::Prelude { is_func } = info.kind {
            let shadowed = if is_func {
                entry_top_vals.contains(&info.name)
            } else {
                entry_top_types.contains(&info.name)
                    || (EMBEDDED_PRELUDE_STRUCT_NAMES
                        .binary_search(&raw_name)
                        .is_ok()
                        && entry_top_vals.contains(&info.name))
            };
            if shadowed
                && EMBEDDED_PRELUDE_EXPORT_NAMES
                    .binary_search(&raw_name)
                    .is_ok()
            {
                let m = format!("{PRELUDE_MANGLE_PREFIX}{raw_name}");
                used_names.insert(m.clone());
                table.insert(def_id, m);
            }
            continue;
        }
        let group_key = (info.unit, info.visibility, info.name);
        if let Some(existing) = group_mangled.get(&group_key) {
            table.insert(def_id, existing.clone());
            continue;
        }
        let vis_tag = match info.visibility {
            Visibility::Public => "pub_",
            Visibility::Local => "loc_",
        };
        let mut cand = format!("__zed_u{}_{vis_tag}{raw_name}", info.unit.0);
        let mut salt = 0usize;
        while !used_names.insert(cand.clone()) {
            salt += 1;
            cand = format!("__zed_u{}_{vis_tag}s{salt}_{raw_name}", info.unit.0);
        }
        group_mangled.insert(group_key, cand.clone());
        table.insert(def_id, cand);
    }
    (table, used_names)
}

/// Collects the subset of mangled `DefId`s that can be invoked as a unary
/// (zero-argument UFCS) callable, so non-unary functions never become field
/// disambiguation candidates.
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
            let mut id = raw_id;
            while let Some(Decl::Annotated { decl, .. }) = unit.parsed.arena.decl(id) {
                id = *decl;
            }
            if let Some(Decl::Function { params, .. } | Decl::Method { params, .. }) =
                unit.parsed.arena.decl(id)
                && !params.is_empty()
                && params.iter().skip(1).all(|p| p.default.is_some())
                && let Some(def_id) = unit_res.decl_def(id)
                && mangled.contains_key(&def_id)
            {
                unary.insert(def_id);
            }
        }
    }
    let has_prelude_fn = mangled.keys().any(|&id| {
        resolved
            .defs
            .get(id)
            .is_some_and(|i| matches!(i.kind, DefKind::Prelude { is_func: true }))
    });
    if has_prelude_fn {
        let prelude_unary = embedded_prelude_unary_names();
        for &def_id in mangled.keys() {
            if let Some(info) = resolved.defs.get(def_id)
                && matches!(info.kind, DefKind::Prelude { is_func: true })
                && prelude_unary.contains(interner.resolve_or_empty(info.name))
            {
                unary.insert(def_id);
            }
        }
    }
    unary
}

fn embedded_prelude_unary_names() -> BTreeSet<String> {
    let mut interner = Interner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    let mut names = BTreeSet::new();
    for unit in &loaded.units {
        for &raw_id in &unit.parsed.top_decls {
            let mut id = raw_id;
            while let Some(Decl::Annotated { decl, .. }) = unit.parsed.arena.decl(id) {
                id = *decl;
            }
            if let Some(
                Decl::Function {
                    local: false,
                    name,
                    params,
                    ..
                }
                | Decl::Method {
                    local: false,
                    name,
                    params,
                    ..
                },
            ) = unit.parsed.arena.decl(id)
                && !params.is_empty()
                && params.iter().skip(1).all(|p| p.default.is_some())
            {
                names.insert(interner.resolve_or_empty(*name).to_owned());
            }
        }
    }
    names
}

pub(crate) fn resolution_has_unary_def(
    res: &Resolution,
    resolved: &ResolvedWorkspace,
    unary_defs: &FastHashSet<DefId>,
) -> bool {
    matches!(
        res,
        Resolution::Ufcs { candidates, .. }
            if resolved
                .overload_candidates(*candidates)
                .iter()
                .any(|d| unary_defs.contains(d))
    )
}

pub(crate) fn find_member_ident_span(
    source: &str,
    arena: &AstArena,
    receiver: ExprId,
    expr_end: usize,
    member: SymId,
    interner: &Interner,
) -> Option<(usize, usize)> {
    let r_span = arena.expr_span(receiver)?;
    let tail = source.get(r_span.end.as_usize()..expr_end)?;
    let dot_rel = tail.find('.')?;
    let orig = interner.resolve_or_empty(member);
    let ident_rel = find_ident_offset(&tail[dot_rel + 1..], orig)?;
    let start = r_span.end.as_usize() + dot_rel + 1 + ident_rel;
    Some((start, start + orig.len()))
}

pub(crate) fn decl_header_parts(
    arena: &AstArena,
    id: DeclId,
    interner: &Interner,
) -> Option<(&'static str, String)> {
    match arena.decl(id)? {
        Decl::Function { name, .. } | Decl::Signature { name, .. } => {
            Some(("", interner.resolve_or_empty(*name).to_owned()))
        }
        Decl::Bind { targets, .. } => match targets.first()? {
            BindTarget::Name(sym) => Some(("", interner.resolve_or_empty(*sym).to_owned())),
            BindTarget::Wild => None,
        },
        Decl::Struct { name, .. } => Some(("struct ", interner.resolve_or_empty(*name).to_owned())),
        Decl::TypeAlias { name, .. } => {
            Some(("type ", interner.resolve_or_empty(*name).to_owned()))
        }
        _ => None,
    }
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

pub(crate) fn resolve_mangled_or_shim(
    res: &Resolution,
    ctx: &LinkCtx<'_>,
    shims: &mut OverloadShimRegistry,
    used_names: &mut BTreeSet<String>,
) -> Option<String> {
    if ctx.mangled.is_empty() {
        return None;
    }
    if let Some(direct) = resolve_mangled_target(res, ctx.resolved, ctx.mangled) {
        return Some(direct);
    }
    let (orig_sym, cands) = match res {
        Resolution::Overload(set_id) => {
            let set = ctx.resolved.overloads.get(*set_id)?;
            (set.name, set.candidates)
        }
        Resolution::Ufcs {
            method_name,
            candidates,
        } => (*method_name, ctx.resolved.overload_candidates(*candidates)),
        _ => return None,
    };
    // Filter out unmangled block-local functions (`!info.is_top`) before
    // interning so sibling blocks share one shim key without `O(k^2)` churn.
    let top_cands: Vec<DefId> = cands
        .iter()
        .copied()
        .filter(|d| ctx.resolved.defs.get(*d).is_none_or(|info| info.is_top))
        .collect();
    if top_cands.is_empty() || !top_cands.iter().any(|d| ctx.mangled.contains_key(d)) {
        return None;
    }
    if let Some(first) = ctx.mangled.get(&top_cands[0])
        && top_cands.iter().all(|d| ctx.mangled.get(d) == Some(first))
    {
        return Some(first.clone());
    }
    let orig = ctx.interner.resolve_or_empty(orig_sym);
    Some(shims.intern(orig, &top_cands, used_names))
}

/// One candidate `recv.field` site in a linked unit whose field name matches a
/// mangled unary callable in scope.
pub(crate) struct FieldUfcsCandidate {
    /// Index of the owning unit in `compile_order` order.
    pub(crate) unit_idx: usize,
    /// Full `Expr::Field` end byte in the unit's original source.
    pub(crate) expr_end: usize,
    /// Start byte of the `.field` identifier in the unit's original source.
    pub(crate) ident_start: usize,
    /// End byte of the `.field` identifier in the unit's original source.
    pub(crate) ident_end: usize,
    /// Original unmangled field name (used to test record field membership).
    pub(crate) orig: String,
    /// Mangled callee name to substitute if disambiguated as zero-arg UFCS.
    pub(crate) target: String,
}

/// Per-unit original source and non-field committed edits for multi-unit assembly.
pub(crate) struct UnitDraftSpec<'a> {
    pub(crate) unit_id: UnitId,
    pub(crate) file_id: FileId,
    pub(crate) source: &'a str,
    pub(crate) base_edits: Vec<(usize, usize, String)>,
}

/// Assembles all drafted units (plus any cross-unit overload shims) into a
/// single linked source string and exact [`LinkedSpanMap`].
pub(crate) fn assemble_units_mapped(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    units: &[UnitDraftSpec<'_>],
    shims: &OverloadShimRegistry,
) -> (String, LinkedSpanMap) {
    let empty_by_unit = vec![Vec::new(); units.len()];
    let (draft, _, span_map) =
        assemble_draft_mapped(ws, ctx, units, &empty_by_unit, &[], &[], shims);
    (draft, span_map)
}

/// Disambiguates every [`FieldUfcsCandidate`] to exact monotone fixed-point
/// convergence via receiver-type inspection (zero arbitrary round cap),
/// handling arbitrary `let`-binding chains and nested field/UFCS mixtures.
pub(crate) fn resolve_field_ufcs_rewrites(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    units: &[UnitDraftSpec<'_>],
    candidates: &[FieldUfcsCandidate],
    shims: &OverloadShimRegistry,
    use_embedded_prelude: bool,
) -> (String, LinkedSpanMap) {
    let mut by_unit: Vec<Vec<usize>> = vec![Vec::new(); units.len()];
    for (ci, c) in candidates.iter().enumerate() {
        by_unit[c.unit_idx].push(ci);
    }
    let mut is_ufcs = vec![true; candidates.len()];
    let mut seen_states: BTreeSet<Vec<bool>> = BTreeSet::new();
    seen_states.insert(is_ufcs.clone());

    loop {
        let (draft, cand_ends, span_map) =
            assemble_draft_mapped(ws, ctx, units, &by_unit, candidates, &is_ufcs, shims);
        let prep = prepare_source_with_prelude(&draft, use_embedded_prelude);
        let mut interner = Interner::new();
        let (parsed, _, typed) =
            check_module_source(FileId(0), prep.source.as_ref(), &mut interner);

        let mut field_recv_by_end: FastHashMap<usize, ExprId> = FastHashMap::default();
        for raw in 0..u32::try_from(parsed.arena.expr_count()).unwrap_or(u32::MAX) {
            let eid = ExprId(raw);
            if let Some(Expr::Field { receiver, .. }) = parsed.arena.expr(eid)
                && let Some(sp) = parsed.arena.expr_span(eid)
                && sp.end.as_usize() <= draft.len()
            {
                field_recv_by_end.insert(sp.end.as_usize(), *receiver);
            }
        }

        let mut changed = false;
        for (ci, c) in candidates.iter().enumerate() {
            let Some(&recv_eid) = field_recv_by_end.get(&cand_ends[ci]) else {
                continue;
            };
            let Some(recv_ty) = typed.expr_type(recv_eid) else {
                continue;
            };
            if recv_ty == typed.arena.never {
                continue;
            }
            let fact = lower_type_to_edge_fact(&typed.arena, recv_ty);
            let field_sym = interner.intern(&c.orig);
            let next_is_ufcs = !zir_type_has_field(&fact.ty, field_sym);
            if next_is_ufcs != is_ufcs[ci] {
                is_ufcs[ci] = next_is_ufcs;
                changed = true;
            }
        }
        if !changed || !seen_states.insert(is_ufcs.clone()) {
            return (draft, span_map);
        }
    }
}

fn zir_type_has_field(root: &ZirType, field: SymId) -> bool {
    let mut stack = vec![root];
    let mut saw_non_atom = false;
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Atom(_) => {}
            ZirType::Union(members) => stack.extend(members.iter()),
            ZirType::Record(fields) => {
                saw_non_atom = true;
                if !fields.iter().any(|(sym, _)| *sym == field) {
                    return false;
                }
            }
            _ => return false,
        }
    }
    saw_non_atom
}

fn assemble_draft_mapped(
    ws: &LoadedWorkspace,
    ctx: &LinkCtx<'_>,
    units: &[UnitDraftSpec<'_>],
    by_unit: &[Vec<usize>],
    candidates: &[FieldUfcsCandidate],
    is_ufcs: &[bool],
    shims: &OverloadShimRegistry,
) -> (String, Vec<usize>, LinkedSpanMap) {
    let mut out = String::new();
    let mut mapped_ends = vec![0usize; candidates.len()];
    let mut span_map = LinkedSpanMap::new();
    let mut unit_rewrites: BTreeMap<UnitId, (String, Vec<AppliedRun>)> = BTreeMap::new();

    for (uidx, spec) in units.iter().enumerate() {
        let unit_cands = &by_unit[uidx];
        let mut edits = Vec::with_capacity(spec.base_edits.len() + unit_cands.len());
        edits.extend(spec.base_edits.iter().cloned());
        let mut probe_pos = Vec::with_capacity(unit_cands.len());
        for &ci in unit_cands {
            let c = &candidates[ci];
            if is_ufcs[ci] {
                edits.push((c.ident_start, c.ident_end, c.target.clone()));
            }
            probe_pos.push(c.expr_end);
        }
        let (rewritten, unit_mapped, runs) = apply_edits_tracked(spec.source, edits, &probe_pos);
        let leading_trim = rewritten.len().saturating_sub(rewritten.trim_start().len());
        let trimmed = rewritten.trim();
        if !trimmed.is_empty() {
            if !out.is_empty() {
                out.push_str("\n\n");
            }
            let base_offset = out.len();
            out.push_str(trimmed);
            record_unit_segments(
                &runs,
                spec.file_id,
                leading_trim,
                trimmed.len(),
                base_offset,
                &mut span_map,
            );
            for (&ci, pos_in_unit) in unit_cands.iter().zip(unit_mapped) {
                mapped_ends[ci] =
                    base_offset.saturating_add(pos_in_unit.saturating_sub(leading_trim));
            }
        }
        if !shims.is_empty() {
            unit_rewrites.insert(spec.unit_id, (rewritten, runs));
        }
    }
    if !shims.is_empty() {
        let shim_code = shims.emit_shims(ws, ctx.resolved, ctx.mangled, &unit_rewrites);
        let trimmed = shim_code.trim();
        if !trimmed.is_empty() {
            if !out.is_empty() {
                out.push_str("\n\n");
            }
            out.push_str(trimmed);
        }
    }
    out.push('\n');
    (out, mapped_ends, span_map)
}
