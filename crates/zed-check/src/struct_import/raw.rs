//! Iterative bottom-up `StructField::Import` raw-field expansion keyed by
//! lexical resolver [`DefId`] (`R6-R8-U1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, StructField, TypeId as AstTypeId};

use crate::diag::E_UNKNOWN_TYPE;
use crate::env::TypeEnv;

/// Unlowered field collected during iterative `struct` `import` expansion.
#[derive(Clone, Debug)]
pub(crate) struct RawStructField {
    pub(crate) name: SymId,
    pub(crate) ast_ty: AstTypeId,
    pub(crate) default: Option<ExprId>,
    pub(crate) span: Span,
    pub(crate) alias_spans: Vec<Span>,
    pub(crate) ty_span: Option<Span>,
    pub(crate) from_import: bool,
}

/// Plan queued onto `ty_lower::LowerCtx` to finish lowering a `struct` without recursion.
#[derive(Clone, Debug)]
pub(crate) struct StructLowerPlan {
    pub(crate) def_id: DefId,
    pub(crate) name: SymId,
    pub(crate) span: Span,
    pub(crate) raw_fields: Vec<RawStructField>,
}

/// Top-level convenience wrapper for [`collect_raw_fields`]
/// when `env.struct_by_name` already holds strictly `root_scope` structs.
pub(crate) fn collect_raw_struct_fields(
    env: &mut TypeEnv,
    ast: &AstArena,
    interner: &Interner,
    root_def: DefId,
) -> Option<StructLowerPlan> {
    collect_raw_fields(env, ast, None, interner, root_def)
}

/// Iteratively expands `StructField::Import` chains for `root_def` bottom-up
/// per imported struct so intermediate default overrides propagate transitively
/// (`Base -> Mid(override) -> Sub`), resolving imports by lexical `DefId`.
pub(crate) fn collect_raw_fields(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved_unit: Option<&ResolvedUnit>,
    interner: &Interner,
    root_def: DefId,
) -> Option<StructLowerPlan> {
    let root_decl = *env.struct_ast_decls.get(&root_def)?;
    let root_span = ast.decl_span(root_decl).unwrap_or_else(Span::synthetic);
    let root_name = match ast.decl(root_decl) {
        Some(Decl::Struct { name, .. }) => *name,
        _ => return None,
    };
    let mut active: FastHashSet<DefId> = FastHashSet::default();
    let mut resolved: FastHashMap<DefId, Vec<RawStructField>> = FastHashMap::default();
    let mut stack: Vec<(DefId, bool)> = vec![(root_def, false)];
    let mut raw_fields = Vec::new();
    while let Some((def_id, ready)) = stack.pop() {
        if def_id != root_def && resolved.contains_key(&def_id) {
            continue;
        }
        if !ready {
            if !active.insert(def_id) {
                continue;
            }
            stack.push((def_id, true));
            push_import_deps(
                env,
                ast,
                resolved_unit,
                interner,
                def_id,
                &active,
                &resolved,
                &mut stack,
            );
            continue;
        }
        active.remove(&def_id);
        let merged = collect_single_struct_raw_fields(
            env,
            ast,
            resolved_unit,
            def_id,
            &resolved,
            def_id != root_def,
        );
        if def_id == root_def {
            raw_fields = merged;
        } else {
            resolved.insert(def_id, merged);
        }
    }
    Some(StructLowerPlan {
        def_id: root_def,
        name: root_name,
        span: root_span,
        raw_fields,
    })
}

fn resolve_import_target(
    env: &TypeEnv,
    resolved_unit: Option<&ResolvedUnit>,
    decl_id: DeclId,
    f_idx: usize,
    path: &[SymId],
) -> Option<DefId> {
    if let Some(ru) = resolved_unit
        && let Some(res) = ru.struct_import_resolution(decl_id, f_idx)
    {
        return match res {
            Resolution::Single(def_id) => Some(*def_id),
            _ => None,
        };
    }
    if path.len() == 1 {
        env.struct_by_name.get(&path[0]).copied()
    } else {
        None
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "import dependency push inspects env, ast, lexical resolution, cycle sets, and worklist"
)]
fn push_import_deps(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved_unit: Option<&ResolvedUnit>,
    interner: &Interner,
    def_id: DefId,
    active: &FastHashSet<DefId>,
    resolved: &FastHashMap<DefId, Vec<RawStructField>>,
    stack: &mut Vec<(DefId, bool)>,
) {
    let Some(&decl_id) = env.struct_ast_decls.get(&def_id) else {
        return;
    };
    let Some(Decl::Struct { fields, .. }) = ast.decl(decl_id) else {
        return;
    };
    for (f_idx, field) in fields.iter().enumerate().rev() {
        let StructField::Import {
            path, span: ispan, ..
        } = field
        else {
            continue;
        };
        if let Some(base_def) = resolve_import_target(env, resolved_unit, decl_id, f_idx, path) {
            if active.contains(&base_def) {
                env.push_diag(DiagDoc::error(
                    E_UNKNOWN_TYPE,
                    *ispan,
                    "cyclic `struct` import chain",
                ));
            } else if !resolved.contains_key(&base_def) {
                stack.push((base_def, false));
            }
        } else {
            let display = path
                .iter()
                .map(|&s| interner.resolve(s).unwrap_or("?"))
                .collect::<Vec<_>>()
                .join(".");
            env.push_diag(DiagDoc::error(
                E_UNKNOWN_TYPE,
                *ispan,
                format!("unknown imported struct `{display}`"),
            ));
        }
    }
}

fn collect_single_struct_raw_fields(
    env: &TypeEnv,
    ast: &AstArena,
    resolved_unit: Option<&ResolvedUnit>,
    def_id: DefId,
    resolved: &FastHashMap<DefId, Vec<RawStructField>>,
    dedup: bool,
) -> Vec<RawStructField> {
    let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut out: Vec<RawStructField> = Vec::new();
    let Some(&decl_id) = env.struct_ast_decls.get(&def_id) else {
        return out;
    };
    let Some(Decl::Struct { fields, .. }) = ast.decl(decl_id) else {
        return out;
    };
    for (f_idx, field) in fields.iter().enumerate() {
        match field {
            StructField::Typed {
                name,
                ty,
                default,
                span,
                ..
            } => push_or_merge_raw(
                &mut seen,
                &mut out,
                RawStructField {
                    name: *name,
                    ast_ty: *ty,
                    default: *default,
                    span: *span,
                    alias_spans: Vec::new(),
                    ty_span: ast.type_span(*ty),
                    from_import: false,
                },
                dedup,
            ),
            StructField::Import { path, .. } => {
                if let Some(base_def) =
                    resolve_import_target(env, resolved_unit, decl_id, f_idx, path)
                    && let Some(imp_fields) = resolved.get(&base_def)
                {
                    for ff in imp_fields {
                        let mut imported = ff.clone();
                        imported.from_import = true;
                        push_or_merge_raw(&mut seen, &mut out, imported, dedup);
                    }
                }
            }
        }
    }
    out
}

/// Preserves both the overriding field span and all merged imported binder spans.
pub(crate) fn merge_field_spans(
    primary: &mut Span,
    ty_span: &mut Option<Span>,
    aliases: &mut Vec<Span>,
    raw: &RawStructField,
) {
    let mut add = |sp: Span, cur: Span| {
        if sp != cur && !aliases.contains(&sp) {
            aliases.push(sp);
        }
    };
    if !raw.from_import {
        let prev = *primary;
        *primary = raw.span;
        *ty_span = raw.ty_span;
        add(prev, *primary);
    } else {
        add(raw.span, *primary);
    }
    for &sp in &raw.alias_spans {
        add(sp, *primary);
    }
}

fn push_or_merge_raw(
    seen: &mut FastHashMap<SymId, usize>,
    out: &mut Vec<RawStructField>,
    ff: RawStructField,
    dedup: bool,
) {
    if !dedup {
        out.push(ff);
        return;
    }
    if let Some(&idx) = seen.get(&ff.name) {
        let existing = &mut out[idx];
        if !ff.from_import {
            existing.from_import = false;
            existing.ast_ty = ff.ast_ty;
        }
        merge_field_spans(
            &mut existing.span,
            &mut existing.ty_span,
            &mut existing.alias_spans,
            &ff,
        );
        if ff.default.is_some() && (!ff.from_import || existing.default.is_none()) {
            existing.default = ff.default;
        }
    } else {
        seen.insert(ff.name, out.len());
        out.push(ff);
    }
}
