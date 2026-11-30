//! Alpha-normalized framed BLAKE3 content addressing for unit export surfaces.
//!
//! [`compute_unit_export_address`] hashes publicly exported declarations under
//! `Domain::Module` so comments, whitespace, file paths, declaration order,
//! local binder names, multi-hop/recursive local helper names, and
//! multi-parameter positional parameter names leave the digest invariant while
//! any interface or semantic body change produces a distinct digest.

use std::collections::BTreeMap;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ExprId, Param, PatId, StmtId, TypeId};

use crate::export_hash_expr::{hash_ident_ref, hash_step_expr, hash_step_stmt, hash_struct_decl};
use crate::export_hash_local::compute_local_helper_hashes;
use crate::export_hash_ty::{hash_annots, hash_step_pat, hash_step_type, hash_type_params};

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

/// Resolution table for local top-level helpers and active SCC recursion slots.
pub(crate) struct LocalHashEnv<'a> {
    pub(crate) resolved: &'a BTreeMap<SymId, Digest>,
    pub(crate) self_sym: Option<SymId>,
    pub(crate) scc_slots: &'a BTreeMap<SymId, u32>,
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
    let local_hashes = compute_local_helper_hashes(arena, top_decls, interner);
    let empty_scc = BTreeMap::new();
    let env = LocalHashEnv {
        resolved: &local_hashes,
        self_sym: None,
        scc_slots: &empty_scc,
    };

    let mut summaries = Vec::new();
    for &raw_id in top_decls {
        let inner = strip_annots(arena, raw_id);
        if is_local_decl(arena, inner) || is_non_export_decl(arena, inner) {
            continue;
        }
        let Some((name, kind)) = export_name_kind(arena, inner, interner) else {
            continue;
        };
        let digest = hash_decl_alpha(arena, raw_id, interner, &env, true);
        summaries.push(ExportSummary { name, kind, digest });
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

pub(crate) enum HashWork {
    Decl(DeclId),
    Stmt(StmtId),
    Expr(ExprId),
    NameRef(SymId),
    Type(TypeId),
    Pat(PatId),
    BindLocal(SymId),
    PushScope,
    PopScope,
}

pub(crate) struct AlphaScope {
    scopes: Vec<Vec<(SymId, u32)>>,
    next_slot: u32,
}

impl AlphaScope {
    fn new() -> Self {
        Self {
            scopes: vec![Vec::new()],
            next_slot: 0,
        }
    }

    pub(crate) fn push_scope(&mut self) {
        self.scopes.push(Vec::new());
    }

    pub(crate) fn pop_scope(&mut self) {
        if self.scopes.len() > 1 {
            let _ = self.scopes.pop();
        }
    }

    pub(crate) fn bind(&mut self, sym: SymId) -> u32 {
        let slot = self.next_slot;
        self.next_slot = self.next_slot.saturating_add(1);
        if let Some(top) = self.scopes.last_mut() {
            top.push((sym, slot));
        }
        slot
    }

    pub(crate) fn lookup(&self, sym: SymId) -> Option<u32> {
        for scope in self.scopes.iter().rev() {
            for &(s, slot) in scope.iter().rev() {
                if s == sym {
                    return Some(slot);
                }
            }
        }
        None
    }
}

pub(crate) fn hash_decl_alpha(
    arena: &AstArena,
    root: DeclId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    include_decl_name: bool,
) -> Digest {
    let mut hasher = Hasher::new(Domain::Ast);
    let mut alpha = AlphaScope::new();
    let mut work = vec![HashWork::Decl(root)];
    let mut is_root = true;

    while let Some(item) = work.pop() {
        match item {
            HashWork::BindLocal(sym) => {
                let slot = alpha.bind(sym);
                hasher.write_tag(0xA0);
                hasher.write_u32(slot);
            }
            HashWork::NameRef(sym) => {
                hash_ident_ref(sym, interner, local_env, &alpha, &mut hasher);
            }
            HashWork::PushScope => alpha.push_scope(),
            HashWork::PopScope => alpha.pop_scope(),
            HashWork::Decl(id) => {
                let is_annot = matches!(arena.decl(id), Some(Decl::Annotated { .. }));
                let keep_name = is_root && include_decl_name;
                let bind_in_alpha = !is_root;
                if !is_annot {
                    is_root = false;
                }
                hash_step_decl(
                    arena,
                    id,
                    interner,
                    keep_name,
                    bind_in_alpha,
                    &mut hasher,
                    &mut alpha,
                    &mut work,
                );
            }
            HashWork::Stmt(id) => {
                hash_step_stmt(
                    arena,
                    id,
                    interner,
                    local_env,
                    &mut hasher,
                    &alpha,
                    &mut work,
                );
            }
            HashWork::Expr(id) => {
                hash_step_expr(
                    arena,
                    id,
                    interner,
                    local_env,
                    &mut hasher,
                    &alpha,
                    &mut work,
                );
            }
            HashWork::Type(id) => hash_step_type(arena, id, interner, &mut hasher, &mut work),
            HashWork::Pat(id) => {
                hash_step_pat(arena, id, interner, &mut hasher, &mut alpha, &mut work);
            }
        }
    }
    hasher.finish()
}

#[expect(
    clippy::too_many_arguments,
    reason = "declaration alpha-hasher updates shared hasher, alpha scope, and worklist"
)]
fn hash_step_decl(
    arena: &AstArena,
    id: DeclId,
    interner: &StringInterner,
    include_name: bool,
    bind_in_alpha: bool,
    h: &mut Hasher,
    alpha: &mut AlphaScope,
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
                params,
                *ret_ty,
                *body,
                include_name,
                interner,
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
            h.write_str(interner.resolve_or_empty(*receiver));
            if include_name {
                h.write_str(interner.resolve_or_empty(*name));
            }
            schedule_callable_hash(
                params,
                *ret_ty,
                *body,
                include_name,
                interner,
                h,
                alpha,
                work,
            );
        }
        Decl::Struct {
            name,
            type_params,
            fields,
            ..
        } => hash_struct_decl(*name, include_name, type_params, fields, interner, h, work),
        other => hash_step_non_callable_decl(other, include_name, interner, h, work),
    }
}

fn hash_step_non_callable_decl(
    decl: &Decl,
    include_name: bool,
    interner: &StringInterner,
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
            hash_type_params(type_params, interner, h);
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
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "callable alpha-hasher updates shared hasher, alpha scope, and worklist"
)]
fn schedule_callable_hash(
    params: &[Param],
    ret_ty: Option<TypeId>,
    body: ExprId,
    public_interface: bool,
    interner: &StringInterner,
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
        let slot = alpha.bind(p.name);
        let name_is_public = public_interface && (!p.positional || params.len() == 1);
        if name_is_public {
            h.write_tag(0x20);
            h.write_str(interner.resolve_or_empty(p.name));
        } else {
            h.write_tag(0x21);
            h.write_u32(slot);
        }
    }
    for p in params.iter().rev() {
        if let Some(d) = p.default {
            work.push(HashWork::Expr(d));
        }
        if let Some(t) = p.ty {
            work.push(HashWork::Type(t));
        }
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
                | Decl::Bind { local: true, .. }
                | Decl::Signature { local: true, .. }
        )
    )
}

fn is_non_export_decl(arena: &AstArena, id: DeclId) -> bool {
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

pub(crate) fn decl_primary_sym(arena: &AstArena, id: DeclId) -> Option<SymId> {
    match arena.decl(id) {
        Some(
            Decl::Function { name, .. }
            | Decl::Method { name, .. }
            | Decl::Struct { name, .. }
            | Decl::TypeAlias { name, .. }
            | Decl::Signature { name, .. },
        ) => Some(*name),
        Some(Decl::Bind { targets, .. }) => targets.first().and_then(|t| match t {
            BindTarget::Name(s) => Some(*s),
            BindTarget::Wild => None,
        }),
        _ => None,
    }
}

fn export_name_kind(
    arena: &AstArena,
    id: DeclId,
    interner: &StringInterner,
) -> Option<(String, &'static str)> {
    let kind = match arena.decl(id) {
        Some(Decl::Function { .. }) => "func",
        Some(Decl::Method { .. }) => "method",
        Some(Decl::Struct { .. }) => "struct",
        Some(Decl::TypeAlias { .. }) => "type",
        Some(Decl::Bind { .. }) => "value",
        Some(Decl::Signature { .. }) => "sig",
        _ => return None,
    };
    let sym = decl_primary_sym(arena, id)?;
    Some((interner.resolve_or_empty(sym).to_owned(), kind))
}
