//! Outgoing `(target_unit, symbol_name, Namespace) -> DefFingerprint` query
//! extraction from [`crate::ResolvedUnit`] and [`AstArena`] (`R9-02c/scope-graph-resolver`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::FastHashMap;
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{
    AstArena, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt, StmtId, StructField, Type, TypeId,
};

use crate::export_hash_symbol::{
    DefFingerprint, SymbolQueryEntry, SymbolQueryKey, UnitExportFingerprints, UnitSymbolQueries,
};
use crate::imports::extract_all_imports_from_ast;
use crate::lookup::ResolvedUnit;
use crate::model::{DefId, DefKind, Namespace, Resolution, UnitId};
use crate::units::ImportTarget;

/// Extracts exact resolved outgoing `(target_unit, symbol_name, Namespace) -> DefFingerprint`
/// queries from a resolved unit in strictly `O((E + T + P + Q) log Q)` time.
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
    let mut keys: BTreeSet<SymbolQueryKey> = BTreeSet::new();
    let mut alias_to_unit: FastHashMap<SymId, Vec<String>> = FastHashMap::default();
    let mut whole_unit_targets: BTreeSet<String> = BTreeSet::new();

    collect_import_queries(
        arena,
        top_decls,
        interner,
        &mut alias_to_unit,
        &mut whole_unit_targets,
        &mut keys,
    );
    collect_resolved_def_queries(resolved, interner, unit_names, &mut keys);
    collect_ast_expr_queries(
        arena,
        resolved,
        interner,
        unit_names,
        &alias_to_unit,
        &whole_unit_targets,
        wildcard_units,
        &mut keys,
    );
    collect_type_pat_stmt_queries(
        arena,
        resolved,
        interner,
        &alias_to_unit,
        wildcard_units,
        &mut keys,
    );

    let absent = DefFingerprint::absent();
    let entries = keys
        .into_iter()
        .map(|key| {
            let fingerprint = lookup_unit(&key.target_unit)
                .map_or(absent, |fp| fp.fingerprint(&key.symbol_name, key.namespace));
            SymbolQueryEntry { key, fingerprint }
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
    keys: &mut BTreeSet<SymbolQueryKey>,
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
                for item in items {
                    let sym_str = interner.resolve_or_empty(item.original).to_owned();
                    push_key(keys, &dotted, &sym_str, Namespace::Value);
                    push_key(keys, &dotted, &sym_str, Namespace::Type);
                }
            }
        }
    }
}

fn collect_resolved_def_queries(
    resolved: &ResolvedUnit,
    interner: &StringInterner,
    unit_names: &FastHashMap<UnitId, String>,
    keys: &mut BTreeSet<SymbolQueryKey>,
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

#[expect(
    clippy::too_many_arguments,
    reason = "collects resolved qualified, UFCS, punned, and wildcard expression queries in one pass"
)]
fn collect_ast_expr_queries(
    arena: &AstArena,
    resolved: &ResolvedUnit,
    interner: &StringInterner,
    unit_names: &FastHashMap<UnitId, String>,
    alias_to_unit: &FastHashMap<SymId, Vec<String>>,
    whole_unit_targets: &BTreeSet<String>,
    wildcard_units: &[String],
    keys: &mut BTreeSet<SymbolQueryKey>,
) {
    let mut ufcs_targets: Vec<&str> = whole_unit_targets.iter().map(String::as_str).collect();
    for w in wildcard_units {
        if !whole_unit_targets.contains(w) {
            ufcs_targets.push(w.as_str());
        }
    }

    for raw in 0..arena.expr_count() {
        let eid = ExprId(u32::try_from(raw).unwrap_or(u32::MAX));
        let Some(expr) = arena.expr(eid) else {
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
                let member = interner.resolve_or_empty(*field);
                if let Some(Resolution::UnitQual(uid)) = resolved.expr_resolution(*receiver) {
                    if let Some(target_u) = unit_names.get(uid) {
                        push_key(keys, target_u, member, Namespace::Value);
                    } else if let Some(units) =
                        qualified_receiver_units(arena, *receiver, alias_to_unit)
                    {
                        for u in units {
                            push_key(keys, u, member, Namespace::Value);
                        }
                    }
                } else {
                    for &u in &ufcs_targets {
                        push_key(keys, u, member, Namespace::Value);
                    }
                }
                if let Expr::MethodCall { args, .. } | Expr::MutMethodCall { args, .. } = expr {
                    record_punned_call_args(eid, args, resolved, interner, wildcard_units, keys);
                }
            }
            Expr::Call { args, .. } => {
                record_punned_call_args(eid, args, resolved, interner, wildcard_units, keys);
            }
            Expr::Record(fields) if !wildcard_units.is_empty() => {
                for (idx, field) in fields.iter().enumerate() {
                    if field.value.is_none()
                        && !is_strictly_local_resolution(
                            resolved,
                            resolved.record_field_pun_resolution(eid, idx),
                        )
                    {
                        let s = interner.resolve_or_empty(field.name);
                        for w in wildcard_units {
                            push_key(keys, w, s, Namespace::Value);
                        }
                    }
                }
            }
            Expr::Name(sym)
                if !wildcard_units.is_empty()
                    && !is_strictly_local_resolution(resolved, resolved.expr_resolution(eid)) =>
            {
                let s = interner.resolve_or_empty(*sym);
                for w in wildcard_units {
                    push_key(keys, w, s, Namespace::Value);
                }
            }
            Expr::InfixCall { op, .. } if !wildcard_units.is_empty() => {
                let s = interner.resolve_or_empty(*op);
                for w in wildcard_units {
                    push_key(keys, w, s, Namespace::Value);
                }
            }
            _ => {}
        }
    }
}

fn record_punned_call_args(
    eid: ExprId,
    args: &[zed_syntax::ast::CallArg],
    resolved: &ResolvedUnit,
    interner: &StringInterner,
    wildcard_units: &[String],
    keys: &mut BTreeSet<SymbolQueryKey>,
) {
    if wildcard_units.is_empty() {
        return;
    }
    for (idx, arg) in args.iter().enumerate() {
        if arg.value.is_none()
            && let Some(lbl) = arg.label
            && !is_strictly_local_resolution(resolved, resolved.call_arg_pun_resolution(eid, idx))
        {
            let s = interner.resolve_or_empty(lbl);
            for w in wildcard_units {
                push_key(keys, w, s, Namespace::Value);
            }
        }
    }
}

fn collect_type_pat_stmt_queries(
    arena: &AstArena,
    resolved: &ResolvedUnit,
    interner: &StringInterner,
    alias_to_unit: &FastHashMap<SymId, Vec<String>>,
    wildcard_units: &[String],
    keys: &mut BTreeSet<SymbolQueryKey>,
) {
    for raw in 0..arena.type_count() {
        let tid = TypeId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Type::Name(path) | Type::Apply { path, .. }) = arena.ty(tid) {
            record_path_type_query(
                path,
                resolved,
                resolved.type_resolution(tid),
                interner,
                alias_to_unit,
                wildcard_units,
                keys,
            );
        }
    }
    for raw in 0..arena.pat_count() {
        let pid = PatId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Pat::Ctor { path, .. }) = arena.pat(pid) {
            record_path_type_query(
                path,
                resolved,
                resolved.pat_resolution(pid),
                interner,
                alias_to_unit,
                wildcard_units,
                keys,
            );
        }
    }
    for raw in 0..arena.stmt_count() {
        let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        if let Some(Stmt::Push { target, .. }) = arena.stmt(sid)
            && let [alias, member] = target.path.as_slice()
            && let Some(targets) = alias_to_unit.get(alias)
        {
            for target_u in targets {
                push_key(
                    keys,
                    target_u,
                    interner.resolve_or_empty(*member),
                    Namespace::Value,
                );
            }
        }
    }
    for raw in 0..arena.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        match arena.decl(did) {
            Some(Decl::Push { target, .. }) => {
                if let [alias, member] = target.path.as_slice()
                    && let Some(targets) = alias_to_unit.get(alias)
                {
                    for target_u in targets {
                        push_key(
                            keys,
                            target_u,
                            interner.resolve_or_empty(*member),
                            Namespace::Value,
                        );
                    }
                }
            }
            Some(Decl::Method { receiver, .. }) if !wildcard_units.is_empty() => {
                let s = interner.resolve_or_empty(*receiver);
                for w in wildcard_units {
                    push_key(keys, w, s, Namespace::Type);
                }
            }
            Some(Decl::Struct { fields, .. }) => {
                for (f_idx, field) in fields.iter().enumerate() {
                    if let StructField::Import { path, .. } = field {
                        record_path_type_query(
                            path,
                            resolved,
                            resolved.struct_import_resolution(did, f_idx),
                            interner,
                            alias_to_unit,
                            wildcard_units,
                            keys,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn record_path_type_query(
    path: &[SymId],
    resolved: &ResolvedUnit,
    res: Option<&Resolution>,
    interner: &StringInterner,
    alias_to_unit: &FastHashMap<SymId, Vec<String>>,
    wildcard_units: &[String],
    keys: &mut BTreeSet<SymbolQueryKey>,
) {
    match path {
        [alias, member] => {
            if let Some(targets) = alias_to_unit.get(alias) {
                for target_u in targets {
                    push_key(
                        keys,
                        target_u,
                        interner.resolve_or_empty(*member),
                        Namespace::Type,
                    );
                }
            }
        }
        [single] if !wildcard_units.is_empty() && !is_strictly_local_resolution(resolved, res) => {
            let s = interner.resolve_or_empty(*single);
            for w in wildcard_units {
                push_key(keys, w, s, Namespace::Type);
            }
        }
        _ => {}
    }
}

fn push_key(keys: &mut BTreeSet<SymbolQueryKey>, unit: &str, sym: &str, ns: Namespace) {
    keys.insert(SymbolQueryKey {
        target_unit: unit.to_owned(),
        symbol_name: sym.to_owned(),
        namespace: ns,
    });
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
