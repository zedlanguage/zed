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

/// Unit-wide memoization cache for iterative `StructField::Import` flattening
/// and single-emission missing/cyclic import diagnostics (`R6-R9-U5`).
#[derive(Clone, Debug, Default)]
pub(crate) struct StructImportCache {
    resolved: FastHashMap<DefId, Vec<RawStructField>>,
    reported_unknown: FastHashSet<(DeclId, usize)>,
    reported_cycle: FastHashSet<(DeclId, usize)>,
}

struct RawExpandState {
    active: FastHashSet<DefId>,
    local_resolved: FastHashMap<DefId, Vec<RawStructField>>,
    frame_cyclic: Vec<bool>,
    stack: Vec<(DefId, bool)>,
}

impl RawExpandState {
    fn new(root_def: DefId) -> Self {
        Self {
            active: FastHashSet::default(),
            local_resolved: FastHashMap::default(),
            frame_cyclic: Vec::new(),
            stack: vec![(root_def, false)],
        }
    }

    fn mark_cyclic(&mut self) {
        if let Some(top) = self.frame_cyclic.last_mut() {
            *top = true;
        }
    }

    fn lookup_fields<'a>(
        &'a self,
        cache: &'a StructImportCache,
        def_id: DefId,
    ) -> Option<&'a [RawStructField]> {
        cache
            .resolved
            .get(&def_id)
            .or_else(|| self.local_resolved.get(&def_id))
            .map(Vec::as_slice)
    }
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
/// (`Base -> Mid(override) -> Sub`), resolving imports by lexical `DefId` and
/// memoizing cycle-free flattened fields unit-wide (`R6-R9-U5`).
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
    let mut state = RawExpandState::new(root_def);
    let mut raw_fields = Vec::new();
    while let Some((def_id, ready)) = state.stack.pop() {
        if def_id != root_def {
            if env.struct_import_cache.resolved.contains_key(&def_id) {
                continue;
            }
            if state.local_resolved.contains_key(&def_id) {
                state.mark_cyclic();
                continue;
            }
        }
        if !ready {
            state.active.insert(def_id);
            state.stack.push((def_id, true));
            state.frame_cyclic.push(false);
            push_import_deps(env, ast, resolved_unit, interner, def_id, &mut state);
            continue;
        }
        state.active.remove(&def_id);
        let hit_cycle = state.frame_cyclic.pop().unwrap_or(false);
        if hit_cycle {
            state.mark_cyclic();
        }
        let merged = collect_single_struct_raw_fields(
            env,
            ast,
            resolved_unit,
            def_id,
            &state,
            def_id != root_def,
        );
        if def_id == root_def {
            if !hit_cycle && !env.struct_import_cache.resolved.contains_key(&root_def) {
                let cached = dedup_raw_fields(&merged);
                env.struct_import_cache.resolved.insert(root_def, cached);
            }
            raw_fields = merged;
        } else if hit_cycle {
            state.local_resolved.insert(def_id, merged);
        } else {
            env.struct_import_cache.resolved.insert(def_id, merged);
        }
    }
    Some(StructLowerPlan {
        def_id: root_def,
        name: root_name,
        span: root_span,
        raw_fields,
    })
}

fn dedup_raw_fields(raw_fields: &[RawStructField]) -> Vec<RawStructField> {
    if raw_fields.len() <= 1 {
        return raw_fields.to_vec();
    }
    let mut seen: FastHashMap<SymId, usize> = FastHashMap::default();
    let mut out: Vec<RawStructField> = Vec::with_capacity(raw_fields.len());
    for ff in raw_fields {
        push_or_merge_raw(&mut seen, &mut out, ff.clone(), true);
    }
    out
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

fn push_import_deps(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved_unit: Option<&ResolvedUnit>,
    interner: &Interner,
    def_id: DefId,
    state: &mut RawExpandState,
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
            if state.active.contains(&base_def) {
                state.mark_cyclic();
                if env
                    .struct_import_cache
                    .reported_cycle
                    .insert((decl_id, f_idx))
                {
                    env.push_diag(DiagDoc::error(
                        E_UNKNOWN_TYPE,
                        *ispan,
                        "cyclic `struct` import chain",
                    ));
                }
            } else if state.local_resolved.contains_key(&base_def) {
                state.mark_cyclic();
            } else if !env.struct_import_cache.resolved.contains_key(&base_def) {
                state.stack.push((base_def, false));
            }
        } else if env
            .struct_import_cache
            .reported_unknown
            .insert((decl_id, f_idx))
        {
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
    state: &RawExpandState,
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
                    && let Some(imp_fields) =
                        state.lookup_fields(&env.struct_import_cache, base_def)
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
