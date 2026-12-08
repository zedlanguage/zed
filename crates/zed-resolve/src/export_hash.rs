//! Alpha-normalized framed BLAKE3 content addressing for unit export surfaces.
//!
//! [`compute_unit_export_address`] hashes publicly exported declarations under
//! `Domain::Module` so comments, whitespace, file paths, declaration order,
//! local binder names, multi-hop/recursive local helper names, and
//! multi-parameter positional parameter names leave the digest invariant while
//! any interface or semantic body change produces a distinct digest.

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, ExprId, ImportKind, Param, PatId, StmtId, TypeId,
};

use crate::export_hash_expr::{hash_ident_ref, hash_local_ref, hash_step_expr, hash_step_stmt};
use crate::export_hash_gen::{hash_indexed_def, hash_push};
use crate::export_hash_local::{
    compute_local_helper_hashes, decl_bound_syms, export_decl_kind, is_local_decl,
    is_non_export_decl, strip_annots,
};
use crate::export_hash_ty::{
    AlphaScope, hash_annots, hash_step_pat, hash_step_type, hash_struct_decl, hash_type_params,
};

/// Summary of a single public exported declaration for re-pin change reports.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportSummary {
    /// Exported item name.
    pub name: String,
    /// Static kind label (`"func"`, `"method"`, `"struct"`, `"type"`, `"value"`, `"sig"`).
    pub kind: &'static str,
    /// Alpha-normalized structural digest of this export.
    pub digest: Digest,
}

/// Resolution table for local top-level helpers, unit qualifiers, and active SCC slots.
pub(crate) struct LocalHashEnv<'a> {
    pub(crate) resolved: &'a BTreeMap<SymId, Digest>,
    pub(crate) self_sym: Option<SymId>,
    pub(crate) scc_slots: &'a BTreeMap<SymId, u32>,
    pub(crate) unit_aliases: &'a BTreeMap<SymId, Vec<SymId>>,
    pub(crate) top_non_local: &'a FastHashSet<SymId>,
}

/// Computes the canonical framed BLAKE3-256 content address (`Domain::Module`)
/// of all publicly exported declarations in a unit.
#[must_use]
pub fn compute_unit_export_address(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> Digest {
    let summaries = compute_export_summaries(arena, top_decls, interner);
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_tag(0xE1);
    hasher.write_u64(u64::try_from(summaries.len()).unwrap_or(u64::MAX));
    for item in &summaries {
        hasher.write_str(&item.name);
        hasher.write_str(item.kind);
        hasher.write_digest(item.digest);
    }
    hasher.finish()
}

/// Computes canonical per-export digests in sorted order for re-pin reporting.
#[must_use]
pub fn compute_export_summaries(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
) -> Vec<ExportSummary> {
    let (unit_aliases, top_non_local) = collect_unit_hash_context(arena, top_decls);
    let local_hashes =
        compute_local_helper_hashes(arena, top_decls, interner, &unit_aliases, &top_non_local);
    let empty_scc = BTreeMap::new();
    let env = LocalHashEnv {
        resolved: &local_hashes,
        self_sym: None,
        scc_slots: &empty_scc,
        unit_aliases: &unit_aliases,
        top_non_local: &top_non_local,
    };

    let mut summaries = Vec::new();
    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        if is_local_decl(arena, inner) || is_non_export_decl(arena, inner) {
            continue;
        }
        let Some(kind) = export_decl_kind(arena, inner) else {
            continue;
        };
        let bound = decl_bound_syms(arena, inner);
        if bound.is_empty() {
            continue;
        }
        let base_digest = hash_decl_alpha(arena, raw_id, interner, &env, true);
        let multi = bound.len() > 1;
        for (sym, target_idx) in bound {
            let digest = if multi {
                let mut h = Hasher::new(Domain::Ast);
                h.write_tag(0xE5);
                h.write_digest(base_digest);
                h.write_u64(u64::try_from(target_idx).unwrap_or(u64::MAX));
                h.finish()
            } else {
                base_digest
            };
            summaries.push(ExportSummary {
                name: interner.resolve_or_empty(sym).to_owned(),
                kind,
                digest,
            });
        }
    }
    summaries.sort_by(|a, b| (&a.name, a.kind, a.digest).cmp(&(&b.name, b.kind, b.digest)));
    summaries
}

/// Computes a deterministic list of human-readable export deltas between two versions.
#[must_use]
pub fn diff_export_summaries(old: &[ExportSummary], new: &[ExportSummary]) -> Vec<String> {
    let old_map = group_summaries(old);
    let new_map = group_summaries(new);
    let mut diffs = Vec::new();
    for (&(name, kind), old_digests) in &old_map {
        match new_map.get(&(name, kind)) {
            None => diffs.push(format!("removed {kind} `{name}`")),
            Some(new_digests) if new_digests != old_digests => {
                diffs.push(format!("changed {kind} `{name}`"));
            }
            Some(_) => {}
        }
    }
    for &(name, kind) in new_map.keys() {
        if !old_map.contains_key(&(name, kind)) {
            diffs.push(format!("added {kind} `{name}`"));
        }
    }
    diffs
}

fn group_summaries(items: &[ExportSummary]) -> BTreeMap<(&str, &str), Vec<Digest>> {
    let mut map: BTreeMap<(&str, &str), Vec<Digest>> = BTreeMap::new();
    for item in items {
        map.entry((item.name.as_str(), item.kind))
            .or_default()
            .push(item.digest);
    }
    map
}

/// Collects top-level whole-unit import aliases (`import pkg.a [as alias]`) and
/// non-local top-level bound symbol names for unit-qualifier disambiguation.
fn collect_unit_hash_context(
    arena: &AstArena,
    top_decls: &[DeclId],
) -> (BTreeMap<SymId, Vec<SymId>>, FastHashSet<SymId>) {
    let mut unit_aliases = BTreeMap::new();
    let mut top_non_local = FastHashSet::default();
    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        match arena.decl(inner) {
            Some(Decl::Import {
                path,
                kind: ImportKind::Unit { alias },
                ..
            }) => {
                if let Some(qual) = alias.or_else(|| path.last().copied()) {
                    unit_aliases.insert(qual, path.clone());
                }
            }
            Some(_) if !is_local_decl(arena, inner) => {
                for (sym, _) in decl_bound_syms(arena, inner) {
                    top_non_local.insert(sym);
                }
            }
            _ => {}
        }
    }
    (unit_aliases, top_non_local)
}

pub(crate) enum HashWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
    NameRef(SymId),
    Type(TypeId),
    Pat(PatId),
    BindLocal(SymId),
    BindParam { name: SymId, public_name: bool },
    PushScope,
    PopScope,
    PopTypeScope,
}

pub(crate) fn hash_decl_alpha(
    arena: &AstArena,
    root: DeclId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_decl_name: bool,
) -> Digest {
    let mut h = Hasher::new(Domain::Ast);
    let mut alpha = AlphaScope::new();
    let mut ty_alpha = AlphaScope::new();
    let mut work = vec![HashWork::Decl(root)];
    let mut is_root = true;

    while let Some(item) = work.pop() {
        match item {
            HashWork::BindLocal(sym) => {
                let slot = alpha.bind(sym);
                h.write_tag(0xA0);
                h.write_u32(slot);
            }
            HashWork::BindParam { name, public_name } => {
                let slot = alpha.bind(name);
                if public_name {
                    h.write_tag(0x20);
                    h.write_str(interner.resolve_or_empty(name));
                } else {
                    h.write_tag(0x21);
                    h.write_u32(slot);
                }
            }
            HashWork::NameRef(sym) => hash_ident_ref(sym, interner, local_env, &alpha, &mut h),
            HashWork::PushScope => alpha.push_scope(),
            HashWork::PopScope => alpha.pop_scope(),
            HashWork::PopTypeScope => ty_alpha.pop_scope(),
            HashWork::Decl(id) => {
                let is_annot = matches!(arena.decl(id), Some(Decl::Annotated { .. }));
                let (keep, bind) = (is_root && include_decl_name, !is_root);
                if !is_annot {
                    is_root = false;
                }
                hash_step_decl(
                    arena,
                    id,
                    interner,
                    local_env,
                    keep,
                    bind,
                    &mut h,
                    &mut alpha,
                    &mut ty_alpha,
                    &mut work,
                );
            }
            HashWork::Stmt(id) => {
                hash_step_stmt(arena, id, interner, local_env, &mut h, &alpha, &mut work);
            }
            HashWork::Expr(id) => {
                hash_step_expr(arena, id, interner, local_env, &mut h, &alpha, &mut work);
            }
            HashWork::Type(id) => {
                hash_step_type(arena, id, interner, local_env, &ty_alpha, &mut h, &mut work);
            }
            HashWork::Pat(id) => {
                hash_step_pat(
                    arena, id, interner, local_env, &ty_alpha, &mut h, &mut alpha, &mut work,
                );
            }
        }
    }
    h.finish()
}

#[expect(
    clippy::too_many_arguments,
    reason = "declaration alpha-hasher updates shared hasher, value/type alpha scopes, and worklist"
)]
fn hash_step_decl(
    arena: &AstArena,
    id: DeclId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_name: bool,
    bind_in_alpha: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    ty_alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    let Some(decl) = arena.decl(id) else {
        return;
    };
    match decl {
        Decl::Annotated { annots, decl } => {
            h.write_tag(0x01);
            hash_annots(annots, interner, h, work);
            work.push(HashWork::Decl(*decl));
        }
        Decl::Function { .. } | Decl::Method { .. } => hash_callable_decl(
            decl,
            interner,
            local_env,
            include_name,
            bind_in_alpha,
            h,
            alpha,
            work,
        ),
        Decl::Struct {
            name,
            type_params,
            fields,
            ..
        } => hash_struct_decl(
            *name,
            include_name,
            type_params,
            fields,
            interner,
            local_env,
            ty_alpha,
            h,
            work,
        ),
        Decl::IndexedDef {
            local,
            name,
            keys,
            value,
            boundaries,
        } => hash_indexed_def(
            0x08,
            *local,
            *name,
            keys,
            *value,
            boundaries,
            include_name,
            bind_in_alpha,
            interner,
            h,
            work,
        ),
        Decl::Push { target, value } => {
            hash_push(0x09, target, *value, interner, local_env, alpha, h, work);
        }
        other => hash_step_non_callable_decl(other, include_name, interner, ty_alpha, h, work),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable alpha-hasher updates shared hasher, alpha scope, and worklist"
)]
fn hash_callable_decl(
    decl: &Decl,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_name: bool,
    bind_in_alpha: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    match decl {
        Decl::Function {
            name,
            params,
            ret_ty,
            body,
            ..
        } => {
            h.write_tag(0x02);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            } else if bind_in_alpha {
                h.write_u32(alpha.bind(*name));
            }
            schedule_callable_hash(params, *ret_ty, *body, include_name, h, alpha, work);
        }
        Decl::Method {
            receiver,
            name,
            params,
            ret_ty,
            body,
            ..
        } => {
            h.write_tag(0x03);
            hash_local_ref(*receiver, interner, local_env, h);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            schedule_callable_hash(params, *ret_ty, *body, include_name, h, alpha, work);
        }
        _ => {}
    }
}

fn hash_step_non_callable_decl(
    decl: &Decl,
    include_name: bool,
    interner: &StringInterner,
    ty_alpha: &mut AlphaScope,
    h: &mut Hasher,
    work: &mut Vec<HashWork>,
) {
    match decl {
        Decl::TypeAlias {
            name,
            type_params,
            ty,
            ..
        } => {
            h.write_tag(0x05);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            ty_alpha.push_scope();
            work.push(HashWork::PopTypeScope);
            hash_type_params(type_params, interner, ty_alpha, h);
            work.push(HashWork::Type(*ty));
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            h.write_tag(0x06);
            h.write_u64(u64::try_from(targets.len()).unwrap_or(u64::MAX));
            h.write_bool(ty.is_some());
            for t in targets {
                match t {
                    BindTarget::Name(sym) => {
                        h.write_tag(0x0A);
                        if include_name {
                            h.write_str(interner.resolve_or_empty(*sym));
                        }
                    }
                    BindTarget::Wild => h.write_tag(0x0B),
                }
            }
            work.push(HashWork::Expr(*value));
            if let Some(t) = ty {
                work.push(HashWork::Type(*t));
            }
        }
        Decl::Signature { name, ty, .. } => {
            h.write_tag(0x07);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            work.push(HashWork::Type(*ty));
        }
        other => crate::walk_spec::hash_spec_decl(other, include_name, interner, ty_alpha, h, work),
    }
}

fn schedule_callable_hash(
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    public_interface: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    alpha.push_scope();
    work.push(HashWork::PopScope);
    work.push(HashWork::Expr(body));
    h.write_bool(ret_ty.is_some());
    if let Some(rt) = ret_ty {
        work.push(HashWork::Type(rt));
    }
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
    for p in params {
        h.write_bool(p.positional);
        h.write_bool(p.ty.is_some());
        h.write_bool(p.default.is_some());
    }
    // Match `walk_aux::step_bind_param`: each param's type and default resolve
    // BEFORE introducing that param's own alpha slot.
    for p in params.iter().rev() {
        let public_name = (!p.positional && (public_interface || params.len() >= 2))
            || (public_interface && params.len() == 1);
        work.push(HashWork::BindParam {
            name: p.name,
            public_name,
        });
        if let Some(d) = p.default {
            work.push(HashWork::Expr(d));
        }
        if let Some(t) = p.ty {
            work.push(HashWork::Type(t));
        }
    }
}
