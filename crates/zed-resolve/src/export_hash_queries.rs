//! Outgoing `(target_unit, symbol_name, Namespace) -> DefFingerprint` query extraction.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, InterfaceMember, Pat, PatId, Stmt, StmtId, StructField,
    Type, TypeId,
};

use crate::export_hash_symbol::{
    DefFingerprint, SymbolQueryEntry, SymbolQueryKey, UnitExportFingerprints, UnitSymbolQueries,
};
use crate::imports::extract_all_imports_from_ast;
use crate::lookup::ResolvedUnit;
use crate::model::{DefId, DefKind, Namespace, Resolution, UnitId};
use crate::units::ImportTarget;

type BorrowedKey<'a> = (&'a str, &'a str, Namespace);

struct QueryCtx<'a> {
    arena: &'a AstArena,
    resolved: &'a ResolvedUnit,
    interner: &'a StringInterner,
    unit_names: &'a FastHashMap<UnitId, String>,
    alias_to_unit: &'a FastHashMap<SymId, Vec<String>>,
    wildcard_units: &'a [String],
}

/// Extracts outgoing `(target_unit, symbol_name, Namespace) -> DefFingerprint` queries in
/// `O(E + T + P + Q log Q)` time without per-occurrence `String` allocation.
#[must_use]
pub fn extract_unit_symbol_queries<'a>(
    arena: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &StringInterner,
    unit_names: &FastHashMap<UnitId, String>,
    wildcard_units: &[String],
    lookup_unit: impl Fn(&str) -> Option<&'a UnitExportFingerprints>,
) -> UnitSymbolQueries {
    let (mut owned_units, mut selective_pairs) = (Vec::new(), Vec::new());
    let (mut alias_to_unit, mut whole_unit_targets) = (FastHashMap::default(), BTreeSet::new());
    collect_import_queries(
        arena,
        top_decls,
        interner,
        &mut alias_to_unit,
        &mut whole_unit_targets,
        &mut owned_units,
        &mut selective_pairs,
    );
    let mut keys: FastHashSet<BorrowedKey<'_>> = FastHashSet::default();
    for &(unit_idx, orig) in &selective_pairs {
        let dotted = owned_units[unit_idx].as_str();
        let sym_str = interner.resolve_or_empty(orig);
        push_key(&mut keys, dotted, sym_str, Namespace::Value);
        push_key(&mut keys, dotted, sym_str, Namespace::Type);
    }
    collect_resolved_def_queries(resolved, interner, unit_names, &mut keys);
    let qctx = QueryCtx {
        arena,
        resolved,
        interner,
        unit_names,
        alias_to_unit: &alias_to_unit,
        wildcard_units,
    };
    collect_ast_expr_queries(&qctx, &whole_unit_targets, &mut keys);
    collect_type_pat_stmt_queries(&qctx, &mut keys);

    let absent = DefFingerprint::absent();
    let mut sorted_keys: Vec<BorrowedKey<'_>> = keys.into_iter().collect();
    sorted_keys.sort_unstable();
    let entries = sorted_keys
        .into_iter()
        .map(|(u, sym, namespace)| SymbolQueryEntry {
            fingerprint: lookup_unit(u).map_or(absent, |fp| fp.fingerprint(sym, namespace)),
            key: SymbolQueryKey {
                target_unit: u.to_owned(),
                symbol_name: sym.to_owned(),
                namespace,
            },
        })
        .collect();
    UnitSymbolQueries::from_entries(entries)
}

fn collect_import_queries(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
    alias_to_unit: &mut FastHashMap<SymId, Vec<String>>,
    whole_unit_targets: &mut BTreeSet<String>,
    owned_units: &mut Vec<String>,
    selective_pairs: &mut Vec<(usize, SymId)>,
) {
    for spec in extract_all_imports_from_ast(arena, top_decls) {
        let dotted = format_dotted(interner, &spec.path);
        match &spec.target {
            ImportTarget::Unit { .. } => {
                whole_unit_targets.insert(dotted.clone());
                if let Some(qual) = spec.qualifier() {
                    let list = alias_to_unit.entry(qual).or_default();
                    if !list.contains(&dotted) {
                        list.push(dotted);
                    }
                }
            }
            ImportTarget::Selective(items) => {
                let unit_idx = owned_units.len();
                owned_units.push(dotted);
                for item in items {
                    selective_pairs.push((unit_idx, item.original));
                }
            }
        }
    }
}

fn collect_resolved_def_queries<'a>(
    resolved: &ResolvedUnit,
    interner: &'a StringInterner,
    unit_names: &'a FastHashMap<UnitId, String>,
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    let mut record_def = |def_id: DefId, fallback_ns: Namespace| {
        let Some(info) = resolved.def(def_id) else {
            return;
        };
        if info.unit == resolved.unit || matches!(info.kind, DefKind::Prelude { .. }) {
            return;
        }
        let Some(target_unit) = unit_names.get(&info.unit) else {
            return;
        };
        let ns = def_kind_namespace(info.kind, fallback_ns);
        push_key(keys, target_unit, interner.resolve_or_empty(info.name), ns);
    };

    let mut visit_res = |res: &Resolution, ns: Namespace| match res {
        Resolution::Single(id) => record_def(*id, ns),
        Resolution::Overload(set_id)
        | Resolution::Ufcs {
            candidates: set_id, ..
        } => {
            for &cand in resolved.overload_candidates(*set_id).iter() {
                record_def(cand, ns);
            }
        }
        Resolution::UnitQual(_) | Resolution::Error => {}
    };

    for (_, res) in resolved.expr_resolutions() {
        visit_res(res, Namespace::Value);
    }
    for (_, res) in resolved.type_resolutions() {
        visit_res(res, Namespace::Type);
    }
    for (_, res) in resolved.pat_resolutions() {
        visit_res(res, Namespace::Type);
    }
    for res in resolved.extra_resolutions() {
        visit_res(res, Namespace::Value);
    }
}

fn collect_ast_expr_queries<'a>(
    q: &QueryCtx<'a>,
    whole_unit_targets: &'a BTreeSet<String>,
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    let mut ufcs_targets: Vec<&str> = whole_unit_targets.iter().map(String::as_str).collect();
    for w in q.wildcard_units {
        if !whole_unit_targets.contains(w) {
            ufcs_targets.push(w.as_str());
        }
    }
    for raw in 0..q.arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(expr) = q.arena.expr(eid) else {
            continue;
        };
        match expr {
            Expr::Field { receiver, field }
            | Expr::SafeField { receiver, field }
            | Expr::MethodCall {
                receiver,
                method: field,
                ..
            }
            | Expr::MutMethodCall {
                receiver,
                method: field,
                ..
            } => {
                record_member_access_query(q, &ufcs_targets, *receiver, *field, keys);
                if let Expr::MethodCall { args, .. } | Expr::MutMethodCall { args, .. } = expr {
                    record_punned_call_args(q, eid, args, keys);
                }
            }
            Expr::Call { args, .. } => record_punned_call_args(q, eid, args, keys),
            Expr::Record(fields) if !q.wildcard_units.is_empty() => {
                for (idx, field) in fields.iter().enumerate() {
                    if field.value.is_none()
                        && !is_strictly_local_resolution(
                            q.resolved,
                            q.resolved.record_field_pun_resolution(eid, idx),
                        )
                    {
                        let s = q.interner.resolve_or_empty(field.name);
                        push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Value);
                    }
                }
            }
            Expr::Name(sym)
                if !q.wildcard_units.is_empty()
                    && !is_strictly_local_resolution(
                        q.resolved,
                        q.resolved.expr_resolution(eid),
                    ) =>
            {
                let s = q.interner.resolve_or_empty(*sym);
                push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Value);
            }
            Expr::InfixCall { op, .. } if !q.wildcard_units.is_empty() => {
                let s = q.interner.resolve_or_empty(*op);
                push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Value);
            }
            _ => {}
        }
    }
}

fn record_member_access_query<'a>(
    q: &QueryCtx<'a>,
    ufcs_targets: &[&'a str],
    receiver: ExprId,
    field: SymId,
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    let member = q.interner.resolve_or_empty(field);
    if let Some(Resolution::UnitQual(uid)) = q.resolved.expr_resolution(receiver) {
        if let Some(target_u) = q.unit_names.get(uid) {
            push_key(keys, target_u, member, Namespace::Value);
        } else if let Some(units) = qualified_receiver_units(q.arena, receiver, q.alias_to_unit) {
            for u in units {
                push_key(keys, u, member, Namespace::Value);
            }
        }
    } else {
        for &u in ufcs_targets {
            push_key(keys, u, member, Namespace::Value);
        }
    }
}

fn record_punned_call_args<'a>(
    q: &QueryCtx<'a>,
    eid: ExprId,
    args: &[zed_syntax::ast::CallArg],
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    if q.wildcard_units.is_empty() {
        return;
    }
    for (idx, arg) in args.iter().enumerate() {
        if arg.value.is_none()
            && let Some(lbl) = arg.label
            && !is_strictly_local_resolution(
                q.resolved,
                q.resolved.call_arg_pun_resolution(eid, idx),
            )
        {
            let s = q.interner.resolve_or_empty(lbl);
            push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Value);
        }
    }
}

fn collect_type_pat_stmt_queries<'a>(q: &QueryCtx<'a>, keys: &mut FastHashSet<BorrowedKey<'a>>) {
    for raw in 0..q.arena.type_count() {
        let tid = TypeId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Type::Name(path) | Type::Apply { path, .. }) = q.arena.ty(tid) {
            record_path_type_query(q, path, q.resolved.type_resolution(tid), keys);
        }
    }
    for raw in 0..q.arena.pat_count() {
        let pid = PatId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Pat::Ctor { path, .. }) = q.arena.pat(pid) {
            record_path_type_query(q, path, q.resolved.pat_resolution(pid), keys);
        }
    }
    for raw in 0..q.arena.stmt_count() {
        let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(
            Stmt::Push { target, .. }
            | Stmt::Emit {
                target: Some(target),
                ..
            },
        ) = q.arena.stmt(sid)
        {
            record_push_target_query(q, &target.path, keys);
        }
    }
    collect_decl_queries(q, keys);
}

fn collect_decl_queries<'a>(q: &QueryCtx<'a>, keys: &mut FastHashSet<BorrowedKey<'a>>) {
    for raw in 0..q.arena.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        match q.arena.decl(did) {
            Some(Decl::Push { target, .. }) => record_push_target_query(q, &target.path, keys),
            Some(Decl::Method { receiver, .. }) if !q.wildcard_units.is_empty() => {
                let s = q.interner.resolve_or_empty(*receiver);
                push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Type);
            }
            Some(Decl::Struct { fields, .. }) => {
                for (f_idx, field) in fields.iter().enumerate() {
                    if let StructField::Import { path, .. } = field {
                        let res = q.resolved.struct_import_resolution(did, f_idx);
                        record_path_type_query(q, path, res, keys);
                    }
                }
            }
            Some(Decl::Interface { members, .. }) => {
                for member in members {
                    if let InterfaceMember::Import { path, .. } = member {
                        record_path_type_query(q, path, None, keys);
                    }
                }
            }
            _ => {}
        }
    }
}

fn record_push_target_query<'a>(
    q: &QueryCtx<'a>,
    path: &[SymId],
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    if let [alias, member] = path
        && let Some(targets) = q.alias_to_unit.get(alias)
    {
        for target_u in targets {
            push_key(
                keys,
                target_u,
                q.interner.resolve_or_empty(*member),
                Namespace::Value,
            );
        }
    }
}

fn push_wildcard_keys<'a>(
    keys: &mut FastHashSet<BorrowedKey<'a>>,
    wildcard_units: &'a [String],
    sym: &'a str,
    ns: Namespace,
) {
    for w in wildcard_units {
        push_key(keys, w, sym, ns);
    }
}

fn record_path_type_query<'a>(
    q: &QueryCtx<'a>,
    path: &[SymId],
    res: Option<&Resolution>,
    keys: &mut FastHashSet<BorrowedKey<'a>>,
) {
    match path {
        [alias, member] => {
            if let Some(targets) = q.alias_to_unit.get(alias) {
                for target_u in targets {
                    push_key(
                        keys,
                        target_u,
                        q.interner.resolve_or_empty(*member),
                        Namespace::Type,
                    );
                }
            }
        }
        [single]
            if !q.wildcard_units.is_empty() && !is_strictly_local_resolution(q.resolved, res) =>
        {
            let s = q.interner.resolve_or_empty(*single);
            push_wildcard_keys(keys, q.wildcard_units, s, Namespace::Type);
        }
        _ => {}
    }
}

#[inline]
fn push_key<'a>(
    keys: &mut FastHashSet<BorrowedKey<'a>>,
    unit: &'a str,
    sym: &'a str,
    ns: Namespace,
) {
    keys.insert((unit, sym, ns));
}

fn qualified_receiver_units<'a>(
    arena: &AstArena,
    receiver: ExprId,
    alias_to_unit: &'a FastHashMap<SymId, Vec<String>>,
) -> Option<&'a [String]> {
    let Expr::Name(sym) = arena.expr(receiver)? else {
        return None;
    };
    alias_to_unit.get(sym).map(Vec::as_slice)
}

fn is_strictly_local_resolution(resolved: &ResolvedUnit, res: Option<&Resolution>) -> bool {
    let Some(Resolution::Single(def_id)) = res else {
        return false;
    };
    let Some(info) = resolved.def(*def_id) else {
        return false;
    };
    matches!(
        info.kind,
        DefKind::Param | DefKind::Local | DefKind::TypeParam
    ) || (info.unit == resolved.unit
        && !matches!(info.kind, DefKind::Prelude { .. })
        && !info.kind.is_overloadable())
}

fn format_dotted(interner: &StringInterner, path: &[SymId]) -> String {
    let mut out = String::new();
    for (idx, &seg) in path.iter().enumerate() {
        if idx > 0 {
            out.push('.');
        }
        out.push_str(interner.resolve_or_empty(seg));
    }
    out
}

const fn def_kind_namespace(kind: DefKind, fallback: Namespace) -> Namespace {
    match kind {
        DefKind::Struct | DefKind::Type | DefKind::TypeParam => Namespace::Type,
        DefKind::Value
        | DefKind::Func
        | DefKind::Method { .. }
        | DefKind::Param
        | DefKind::Local
        | DefKind::Field { .. } => Namespace::Value,
        DefKind::Import { .. } | DefKind::Prelude { .. } => fallback,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{PreludeConfig, resolve_unit};
    use zed_span::FileId;
    use zed_syntax::parse_module;

    #[test]
    fn query_helper_edge_branches() {
        let mut interner = StringInterner::new();
        let parsed = parse_module(FileId(0), "main() -> int = 1 + 2;\n", &mut interner);
        let prel = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
        let alias_map = FastHashMap::default();
        assert!(qualified_receiver_units(&parsed.arena, ExprId(0), &alias_map).is_none());
        assert!(qualified_receiver_units(&parsed.arena, ExprId(99_999), &alias_map).is_none());
        assert!(!is_strictly_local_resolution(
            &resolved,
            Some(&Resolution::Single(DefId(99_999)))
        ));
        assert_eq!(
            def_kind_namespace(DefKind::Prelude { is_func: false }, Namespace::Type),
            Namespace::Type
        );
        assert_eq!(
            def_kind_namespace(
                DefKind::Import {
                    target_unit: UnitId(0),
                    target_def: None,
                },
                Namespace::Value
            ),
            Namespace::Value
        );
    }
}
