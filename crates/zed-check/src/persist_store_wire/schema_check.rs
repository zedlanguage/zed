//! Static `with store(...)` facet validation and compile-time schema/migration
//! verification for [`super::check_unit_persist_stores`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Stmt};

use super::StoreOpKind;
use super::spec_parse::{parse_migration_plan_static, parse_schema_spec_str_mut};
use crate::codec::CodecClass;
use crate::env::TypedUnit;
use crate::lit::unescape_string_lit;
use crate::store_schema::{
    E_STORE_MIGRATION_BREAKING, E_STORE_SCHEMA_INVALID, StoreAccessMode, StoreBindingSpec,
    StoreColumnSpec, StoreFieldType, VersionedStoreSchema, check_schema_migration,
    check_store_binding, extract_store_facet_from_ast, validate_store_schema,
};

/// Validates all `with store(...)` bindings and all compile-time literal
/// `store_open` / `store_migrate` schemas in the unit.
pub(crate) fn check_unit_store_facets_and_migrations(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    if interner.get("store").is_some()
        && (interner.get("postgres").is_some()
            || interner.get("file").is_some()
            || interner.get("kv").is_some())
    {
        check_with_store_facets(typed, ast, top_decls, interner);
    }
    if !typed.r7.store_ops.is_empty()
        || interner.get("store_open").is_some()
        || interner.get("store_migrate").is_some()
    {
        check_literal_store_schemas_and_migrations(typed, ast, resolved, interner);
    }
}

fn check_with_store_facets(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) {
    let mut work: Vec<ExprId> = Vec::new();
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
            did = *decl;
        }
        match ast.decl(did) {
            Some(Decl::Bind { value, .. } | Decl::Expr(value)) => work.push(*value),
            Some(Decl::Function { body, .. } | Decl::Method { body, .. }) => work.push(*body),
            _ => {}
        }
    }
    let mut seen_facets = zed_hash::FastHashSet::default();
    while let Some(eid) = work.pop() {
        let Some(expr) = ast.expr(eid) else {
            continue;
        };
        if matches!(expr, Expr::WithFacet { .. }) && seen_facets.insert(eid) {
            let mut cur = eid;
            while let Some(Expr::WithFacet { base, .. }) = ast.expr(cur) {
                seen_facets.insert(cur);
                cur = *base;
            }
            validate_single_store_facet(typed, ast, eid, interner);
        }
        push_expr_children_for_store(ast, expr, &mut work);
    }
}

fn is_persistent_store_backend_call(ast: &AstArena, eid: ExprId, interner: &Interner) -> bool {
    let mut cur = eid;
    while let Some(Expr::WithFacet { base, facet, args }) = ast.expr(cur) {
        if interner.resolve(*facet) == Some("store")
            && !args.is_empty()
            && let Some(arg_expr) = args[0].value
            && let Some(Expr::Call { callee, .. }) = ast.expr(arg_expr)
            && let Some(Expr::Name(kind_sym)) = ast.expr(*callee)
            && matches!(
                interner.resolve(*kind_sym),
                Some("postgres" | "file" | "kv")
            )
        {
            return true;
        }
        cur = *base;
    }
    false
}

fn validate_single_store_facet(
    typed: &mut TypedUnit,
    ast: &AstArena,
    eid: ExprId,
    interner: &mut Interner,
) {
    if !is_persistent_store_backend_call(ast, eid, interner) {
        return;
    }
    let facet = match extract_store_facet_from_ast(ast, eid, interner) {
        Ok(Some(f)) => f,
        Ok(None) => return,
        Err(diag) => {
            typed.diags.push(*diag);
            return;
        }
    };
    let file_codec = facet
        .file_codec_name
        .map(|sym| match interner.resolve(sym).unwrap_or("") {
            "cbor" | "canonical" | "json" | "bincode" | "utf8Text" | "bytes" => {
                CodecClass::CanonicalCodec
            }
            "lossy" => CodecClass::LossyCodec,
            _ => CodecClass::Codec,
        });
    let id_sym = interner.intern("id");
    let cols = vec![StoreColumnSpec::new(id_sym, StoreFieldType::Int64, facet.span).primary_key()];
    let schema = VersionedStoreSchema {
        name: interner.intern("store"),
        version: 1,
        kind: facet.kind,
        commit_strength: facet.commit_strength,
        schema_artifact: facet.target_path,
        columns: cols.clone(),
        unique_indexes: Vec::new(),
        span: facet.span,
    };
    let binding = StoreBindingSpec {
        binding_name: interner.intern("store"),
        schema,
        program_columns: cols,
        access_mode: StoreAccessMode::ReadWrite,
        file_codec,
        commit_mode: facet.commit_mode,
        drift_check: facet.drift_check,
        uses_collision_discharge: false,
        collision_handled: false,
        span: facet.span,
    };
    if let Err(diags) = check_store_binding(&binding, &mut typed.arena, interner) {
        for d in diags {
            typed.diags.push(d);
        }
    }
}

fn check_literal_store_schemas_and_migrations(
    typed: &mut TypedUnit,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    let mut open_by_expr: FastHashMap<ExprId, VersionedStoreSchema> = FastHashMap::default();
    let mut open_by_def: FastHashMap<DefId, VersionedStoreSchema> = FastHashMap::default();
    let ops: Vec<(ExprId, super::StoreOpCall)> = typed
        .r7
        .store_ops
        .iter()
        .map(|(&k, v)| (k, v.clone()))
        .collect();
    for (call_id, op) in &ops {
        if op.kind == StoreOpKind::Open
            && let Some(&s_eid) = op.arg_exprs.first()
            && let Some(Expr::String(sym)) = ast.expr(s_eid)
            && let Some(text) = unescape_string_lit(interner.resolve(*sym).unwrap_or(""))
        {
            match parse_schema_spec_str_mut(&text, op.span, interner) {
                Ok(schema) => {
                    if let Err(diags) = validate_store_schema(&schema, &typed.arena, interner) {
                        for d in diags {
                            typed.diags.push(d);
                        }
                    } else {
                        open_by_expr.insert(*call_id, schema.clone());
                        typed.r7.store_open_schemas.insert(s_eid, schema);
                    }
                }
                Err(msg) => {
                    typed
                        .diags
                        .push(DiagDoc::error(E_STORE_SCHEMA_INVALID, op.span, msg));
                }
            }
        }
    }
    collect_bound_store_schemas(ast, resolved, &open_by_expr, &mut open_by_def);
    for (_, op) in &ops {
        if op.kind == StoreOpKind::Migrate && op.arg_exprs.len() == 3 {
            check_single_migration_call(typed, ast, resolved, &open_by_def, op, interner);
        }
    }
}

fn collect_bound_store_schemas(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    open_by_expr: &FastHashMap<ExprId, VersionedStoreSchema>,
    open_by_def: &mut FastHashMap<DefId, VersionedStoreSchema>,
) {
    let defs_by_name = build_defs_by_name(resolved);
    for i in 0..ast.stmt_count() {
        let sid = zed_syntax::ast::StmtId(i as u32);
        if let Some(Stmt::Bind { targets, value, .. }) = ast.stmt(sid)
            && targets.len() == 1
            && let zed_syntax::ast::BindTarget::Name(sym) = targets[0]
        {
            let inner = peel_else_annot(ast, *value);
            if let Some(schema) = open_by_expr.get(&inner)
                && let Some(sp) = ast.stmt_span(sid)
                && let Some(def_id) = find_def_in_span(&defs_by_name, sym, sp)
            {
                open_by_def.insert(def_id, schema.clone());
            }
        }
    }
    for i in 0..ast.decl_count() {
        let did = DeclId(i as u32);
        if let Some(Decl::Bind { value, .. }) = ast.decl(did) {
            let inner = peel_else_annot(ast, *value);
            if let Some(schema) = open_by_expr.get(&inner)
                && let Some(def_id) = resolved.decl_def(did)
            {
                open_by_def.insert(def_id, schema.clone());
            }
        }
    }
}

pub(super) fn build_defs_by_name(
    resolved: &ResolvedUnit,
) -> FastHashMap<SymId, Vec<(Span, DefId)>> {
    let mut map: FastHashMap<SymId, Vec<(Span, DefId)>> = FastHashMap::default();
    for (id, info) in resolved.defs.iter_enumerated() {
        map.entry(info.name).or_default().push((info.span, id));
    }
    for bucket in map.values_mut() {
        bucket.sort_unstable_by_key(|(sp, _)| (sp.start.0, sp.end.0));
    }
    map
}

pub(super) fn find_def_in_span(
    defs_by_name: &FastHashMap<SymId, Vec<(Span, DefId)>>,
    name: SymId,
    span: Span,
) -> Option<DefId> {
    let bucket = defs_by_name.get(&name)?;
    let start = bucket.partition_point(|(sp, _)| sp.start.0 < span.start.0);
    for &(sp, id) in &bucket[start..] {
        if sp.start.0 > span.end.0 {
            break;
        }
        if sp.end.0 <= span.end.0 {
            return Some(id);
        }
    }
    None
}

fn peel_else_annot(ast: &AstArena, mut eid: ExprId) -> ExprId {
    loop {
        match ast.expr(eid) {
            Some(Expr::Else { expr, .. } | Expr::Annotated { expr, .. }) => eid = *expr,
            _ => return eid,
        }
    }
}

fn check_single_migration_call(
    typed: &mut TypedUnit,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    open_by_def: &FastHashMap<DefId, VersionedStoreSchema>,
    op: &super::StoreOpCall,
    interner: &mut Interner,
) {
    let Some(Expr::String(v2_sym)) = ast.expr(op.arg_exprs[1]) else {
        return;
    };
    let Some(v2_text) = unescape_string_lit(interner.resolve(*v2_sym).unwrap_or("")) else {
        return;
    };
    let v2 = match parse_schema_spec_str_mut(&v2_text, op.span, interner) {
        Ok(s) => s,
        Err(msg) => {
            typed
                .diags
                .push(DiagDoc::error(E_STORE_SCHEMA_INVALID, op.span, msg));
            return;
        }
    };
    if let Err(diags) = validate_store_schema(&v2, &typed.arena, interner) {
        for d in diags {
            typed.diags.push(d);
        }
        return;
    }
    typed
        .r7
        .store_open_schemas
        .insert(op.arg_exprs[1], v2.clone());
    let plan_text = match ast.expr(op.arg_exprs[2]) {
        Some(Expr::String(psym)) => unescape_string_lit(interner.resolve(*psym).unwrap_or("")),
        _ => return,
    };
    let Some(plan_text) = plan_text else {
        return;
    };
    let Some(Resolution::Single(store_def)) = resolved.expr_resolution(op.arg_exprs[0]) else {
        return;
    };
    let Some(v1) = open_by_def.get(store_def) else {
        return;
    };
    let plan =
        match parse_migration_plan_static(v1.version, v2.version, &plan_text, op.span, interner) {
            Ok(p) => p,
            Err(msg) => {
                typed
                    .diags
                    .push(DiagDoc::error(E_STORE_MIGRATION_BREAKING, op.span, msg));
                return;
            }
        };
    if let Err(diags) = check_schema_migration(v1, &v2, &plan, &typed.arena, interner) {
        for d in diags {
            typed.diags.push(d);
        }
    }
}

fn push_expr_children_for_store(ast: &AstArena, expr: &Expr, work: &mut Vec<ExprId>) {
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                work.push(*t);
            }
            for &sid in stmts.iter().rev() {
                match ast.stmt(sid) {
                    Some(Stmt::Bind { value, .. } | Stmt::Expr(value)) => work.push(*value),
                    Some(Stmt::Return(es)) => work.extend(es.iter().copied()),
                    Some(Stmt::Decl(did)) => {
                        if let Some(Decl::Bind { value, .. }) = ast.decl(*did) {
                            work.push(*value);
                        }
                    }
                    _ => {}
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            work.push(*cond);
            work.push(*then_branch);
            if let Some(eb) = else_branch {
                work.push(*eb);
            }
        }
        Expr::WithFacet { base, .. } | Expr::Without { base, .. } => work.push(*base),
        Expr::Else { expr: e, .. } | Expr::Annotated { expr: e, .. } => work.push(*e),
        _ => {}
    }
}

#[cfg(test)]
mod tests {
    use zed_hash::FastHashMap;
    use zed_intern::{Interner, SymId};
    use zed_resolve::{DefId, PreludeConfig, resolve_unit};
    use zed_span::{BytePos, FileId, Span};
    use zed_syntax::ast::{AstArena, Decl, Expr, ExprId, Stmt};

    use super::{StoreOpKind, check_unit_store_facets_and_migrations, find_def_in_span};
    use crate::env::TypeEnv;
    use crate::persist_store_wire::StoreOpCall;

    #[test]
    fn find_def_in_span_handles_missing_break_and_partial_overlap() {
        let mut i = Interner::new();
        let (s_hit, s_miss) = (i.intern("s_hit"), i.intern("s_miss"));
        let mk_sp = |lo: u32, hi: u32| Span::new(FileId(0), BytePos(lo), BytePos(hi));
        let mut defs: FastHashMap<SymId, Vec<(Span, DefId)>> = FastHashMap::default();
        defs.insert(
            s_hit,
            vec![(mk_sp(10, 50), DefId(1)), (mk_sp(60, 70), DefId(2))],
        );
        assert!(find_def_in_span(&defs, s_miss, mk_sp(0, 100)).is_none());
        assert!(find_def_in_span(&defs, s_hit, mk_sp(10, 30)).is_none());
        assert!(find_def_in_span(&defs, s_hit, mk_sp(55, 58)).is_none());
        assert!(find_def_in_span(&defs, s_hit, mk_sp(80, 90)).is_none());

        // Exercise synthetic missing-expr, block `Stmt::Decl(Decl::Bind)`, and bad-escape string edges.
        let sp = Span::synthetic();
        let _ = (
            i.intern("store"),
            i.intern("file"),
            i.intern("store_migrate"),
        );
        let bad_esc = i.intern("\"\\q\"");
        let ok_v2 = i.intern("\"v2:t:file:transactional:id=i64!pk\"");
        let mut ast = AstArena::new();
        let e_bad = ast.alloc_expr(Expr::String(bad_esc), sp);
        let e_ok = ast.alloc_expr(Expr::String(ok_v2), sp);
        let bind_d = ast.alloc_decl(
            Decl::Bind {
                local: true,
                targets: vec![],
                ty: None,
                value: e_ok,
            },
            sp,
        );
        let st_d = ast.alloc_stmt(Stmt::Decl(bind_d), sp);
        let blk = ast.alloc_expr(
            Expr::Block {
                stmts: vec![st_d],
                tail: Some(ExprId(999)),
            },
            sp,
        );
        let top_d = ast.alloc_decl(Decl::Expr(blk), sp);
        let resolved = resolve_unit(&ast, &[top_d], &i, &PreludeConfig::default());
        let mut typed = TypeEnv::new(&resolved, &mut i).into_typed_unit();
        typed.r7.store_ops.insert(
            e_bad,
            StoreOpCall {
                kind: StoreOpKind::Migrate,
                arg_exprs: vec![e_ok, e_bad, e_ok],
                span: sp,
            },
        );
        typed.r7.store_ops.insert(
            e_ok,
            StoreOpCall {
                kind: StoreOpKind::Migrate,
                arg_exprs: vec![e_ok, e_ok, e_bad],
                span: sp,
            },
        );
        check_unit_store_facets_and_migrations(&mut typed, &ast, &[top_d], &resolved, &mut i);
    }
}
