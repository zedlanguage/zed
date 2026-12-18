//! Alpha-normalized framed BLAKE3 content addressing for unit export surfaces.
//!
//! [`compute_unit_export_address`] hashes publicly exported declarations under
//! `Domain::Module` so comments, whitespace, file paths, declaration order,
//! local binder names, multi-hop/recursive local helper names, and
//! multi-parameter positional parameter names leave the digest invariant while
//! any interface or semantic body change produces a distinct digest.

use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, Param, PatId, StmtId, TypeId};

pub(crate) use crate::export_hash_ctx::{
    AlphaHashScratch, collect_unit_hash_context, hash_local_ref, hash_sym_slice, hash_type_path,
};
pub use crate::export_hash_symbol::diff_export_summaries;

use crate::export_hash_expr::{
    hash_decl_bind, hash_decl_dot_meta, hash_decl_indexed, hash_ident_ref, hash_step_expr,
    hash_step_stmt,
};
use crate::export_hash_gen::hash_push;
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

/// Top-level import and binding context for canonical export hashing.
pub(crate) struct UnitHashContext {
    pub(crate) unit_aliases: FastHashMap<SymId, Vec<SymId>>,
    pub(crate) selective_imports: FastHashMap<SymId, Vec<SymId>>,
    pub(crate) top_non_local: FastHashSet<SymId>,
}

/// Resolution table for local top-level helpers, unit qualifiers, and active SCC slots.
pub(crate) struct LocalHashEnv<'a> {
    pub(crate) resolved: &'a FastHashMap<SymId, Digest>,
    pub(crate) self_sym: Option<SymId>,
    pub(crate) scc_slots: &'a FastHashMap<SymId, u32>,
    pub(crate) unit_aliases: &'a FastHashMap<SymId, Vec<SymId>>,
    pub(crate) selective_imports: &'a FastHashMap<SymId, Vec<SymId>>,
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
    let uctx = collect_unit_hash_context(arena, top_decls);
    compute_export_summaries_with_ctx(arena, top_decls, interner, &uctx)
}

pub(crate) fn compute_export_summaries_with_ctx(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &StringInterner,
    uctx: &UnitHashContext,
) -> Vec<ExportSummary> {
    let mut scratch = AlphaHashScratch::new();
    let local_hashes = compute_local_helper_hashes(arena, top_decls, interner, uctx, &mut scratch);
    let empty_scc = FastHashMap::default();
    let env = LocalHashEnv {
        resolved: &local_hashes,
        self_sym: None,
        scc_slots: &empty_scc,
        unit_aliases: &uctx.unit_aliases,
        selective_imports: &uctx.selective_imports,
        top_non_local: &uctx.top_non_local,
    };

    let mut summaries = Vec::with_capacity(top_decls.len());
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
        let base_digest =
            hash_decl_alpha_with_scratch(arena, raw_id, interner, &env, true, &mut scratch);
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

pub(crate) fn hash_decl_alpha_with_scratch(
    arena: &AstArena,
    root: DeclId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_decl_name: bool,
    scratch: &mut AlphaHashScratch,
) -> Digest {
    scratch.reset();
    let alpha = &mut scratch.alpha;
    let ty_alpha = &mut scratch.ty_alpha;
    let work = &mut scratch.work;
    work.push(HashWork::Decl(root));
    let mut h = Hasher::new(Domain::Ast);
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
            HashWork::NameRef(sym) => hash_ident_ref(sym, interner, local_env, alpha, &mut h),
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
                    arena, id, interner, local_env, keep, bind, &mut h, alpha, ty_alpha, work,
                );
            }
            HashWork::Stmt(id) => {
                hash_step_stmt(arena, id, interner, local_env, &mut h, alpha, work);
            }
            HashWork::Expr(id) => {
                hash_step_expr(arena, id, interner, local_env, &mut h, alpha, work);
            }
            HashWork::Type(id) => {
                hash_step_type(arena, id, interner, local_env, ty_alpha, &mut h, work);
            }
            HashWork::Pat(id) => {
                hash_step_pat(
                    arena, id, interner, local_env, ty_alpha, &mut h, alpha, work,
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
    let has_dot_meta = hash_decl_dot_meta(arena, id, decl, interner, h);
    match decl {
        Decl::Annotated { annots, decl } => {
            h.write_tag(0x01);
            hash_annots(annots, interner, h, work);
            work.push(HashWork::Decl(*decl));
        }
        Decl::Function { .. } | Decl::Method { .. } => hash_callable_decl(
            arena,
            id,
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
            arena,
            *name,
            include_name,
            type_params,
            fields,
            arena.struct_laws(id),
            interner,
            local_env,
            ty_alpha,
            h,
            work,
        ),
        Decl::IndexedDef { .. } => {
            hash_decl_indexed(decl, include_name, bind_in_alpha, interner, h, work);
        }
        Decl::Push { target, value } => {
            hash_push(0x09, target, *value, interner, local_env, alpha, h, work);
        }
        other => hash_step_non_callable_decl(
            arena,
            other,
            has_dot_meta,
            include_name,
            bind_in_alpha,
            interner,
            ty_alpha,
            h,
            work,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable alpha-hasher updates shared hasher, alpha scope, and worklist"
)]
fn hash_callable_decl(
    arena: &AstArena,
    id: DeclId,
    decl: &Decl,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_name: bool,
    bind_in_alpha: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    let proofs = arena.decl_proofs(id);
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
            schedule_callable_hash(
                arena,
                params,
                *ret_ty,
                *body,
                proofs,
                include_name,
                h,
                alpha,
                work,
            );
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
            schedule_callable_hash(
                arena,
                params,
                *ret_ty,
                *body,
                proofs,
                include_name,
                h,
                alpha,
                work,
            );
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "non-callable declaration alpha-hasher updates shared hasher, type scope, and worklist"
)]
fn hash_step_non_callable_decl(
    arena: &AstArena,
    decl: &Decl,
    has_dot_meta: bool,
    include_name: bool,
    bind_in_alpha: bool,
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
            local,
            targets,
            ty,
            value,
        } => hash_decl_bind(
            has_dot_meta,
            *local,
            targets,
            *ty,
            *value,
            include_name,
            bind_in_alpha,
            interner,
            h,
            work,
        ),
        Decl::Signature { name, ty, .. } => {
            h.write_tag(0x07);
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            work.push(HashWork::Type(*ty));
        }
        other => crate::walk_spec::hash_spec_decl(
            arena,
            other,
            include_name,
            interner,
            ty_alpha,
            h,
            work,
        ),
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable parameter/proof/body scheduler updates shared hasher, alpha scope, and worklist"
)]
fn schedule_callable_hash(
    arena: &AstArena,
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    proofs: &[ExprId],
    public_interface: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
    work: &mut Vec<HashWork>,
) {
    alpha.push_scope();
    work.push(HashWork::PopScope);
    for &pr in proofs.iter().rev() {
        work.push(HashWork::Expr(pr));
    }
    work.push(HashWork::Expr(body));
    h.write_bool(ret_ty.is_some());
    if let Some(rt) = ret_ty {
        work.push(HashWork::Type(rt));
    }
    h.write_u64(u64::try_from(proofs.len()).unwrap_or(u64::MAX));
    h.write_u64(u64::try_from(params.len()).unwrap_or(u64::MAX));
    for p in params {
        h.write_bool(arena.is_erased_param(p));
        h.write_bool(p.ty.is_some());
        h.write_bool(p.default.is_some());
    }
    // Match `walk_aux::step_bind_param`: each param's type and default resolve
    // BEFORE introducing that param's own alpha slot.
    for p in params.iter().rev() {
        work.push(HashWork::BindParam {
            name: p.name,
            public_name: public_interface || params.len() >= 2,
        });
        if let Some(d) = p.default {
            work.push(HashWork::Expr(d));
        }
        if let Some(t) = p.ty {
            work.push(HashWork::Type(t));
        }
    }
}
