//! Unit import context and canonical symbol/path hashing for [`crate::export_hash`].

use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, Decl, DeclId, ImportKind};

use crate::export_hash::{HashWork, LocalHashEnv, UnitHashContext};
use crate::export_hash_expr::has_local_binding;
use crate::export_hash_local::{decl_bound_syms, is_local_decl, strip_annots};
use crate::export_hash_ty::AlphaScope;

/// Reusable scratch buffers for [`crate::export_hash::hash_decl_alpha_with_scratch`].
pub(crate) struct AlphaHashScratch {
    pub(crate) alpha: AlphaScope,
    pub(crate) ty_alpha: AlphaScope,
    pub(crate) work: Vec<HashWork>,
}

impl AlphaHashScratch {
    pub(crate) fn new() -> Self {
        Self {
            alpha: AlphaScope::new(),
            ty_alpha: AlphaScope::new(),
            work: Vec::new(),
        }
    }

    pub(crate) fn reset(&mut self) {
        self.alpha.reset();
        self.ty_alpha.reset();
        self.work.clear();
    }
}

pub(crate) fn hash_sym_slice(syms: &[SymId], interner: &StringInterner, h: &mut Hasher) {
    h.write_u64(u64::try_from(syms.len()).unwrap_or(u64::MAX));
    for &s in syms {
        h.write_str(interner.resolve_or_empty(s));
    }
}

/// Collects unit aliases, selective imports, and non-local top-level bindings.
pub(crate) fn collect_unit_hash_context(arena: &AstArena, top_decls: &[DeclId]) -> UnitHashContext {
    let mut unit_aliases = FastHashMap::default();
    let mut selective_imports = FastHashMap::default();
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
            Some(Decl::Import {
                path,
                kind: ImportKind::Selective { names },
                ..
            }) => {
                for &name in names {
                    let full = path.iter().copied().chain([name]).collect();
                    selective_imports.insert(name, full);
                }
            }
            Some(_) if !is_local_decl(arena, inner) => {
                top_non_local.extend(decl_bound_syms(arena, inner).into_iter().map(|(s, _)| s));
            }
            _ => {}
        }
    }
    UnitHashContext {
        unit_aliases,
        selective_imports,
        top_non_local,
    }
}

pub(crate) fn hash_local_ref(
    sym: SymId,
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    h: &mut Hasher,
) {
    if local_env.self_sym == Some(sym) {
        h.write_tag(0x49);
    } else if let Some(&scc_slot) = local_env.scc_slots.get(&sym) {
        h.write_tag(0x62);
        h.write_u32(scc_slot);
    } else if let Some(&local_digest) = local_env.resolved.get(&sym) {
        h.write_tag(0x47);
        h.write_digest(local_digest);
    } else if !local_env.top_non_local.contains(&sym)
        && let Some(imp) = local_env.selective_imports.get(&sym)
    {
        h.write_tag(0x4A);
        hash_sym_slice(imp, interner, h);
    } else {
        h.write_tag(0x48);
        h.write_str(interner.resolve_or_empty(sym));
    }
}

pub(crate) fn hash_type_path(
    path: &[SymId],
    interner: &StringInterner,
    local_env: &LocalHashEnv<'_>,
    ty_alpha: &AlphaScope,
    h: &mut Hasher,
) {
    if let [sym] = path {
        if let Some(slot) = ty_alpha.lookup(*sym) {
            h.write_tag(0x69);
            h.write_u32(slot);
        } else {
            h.write_tag(0x6A);
            hash_local_ref(*sym, interner, local_env, h);
        }
    } else {
        h.write_tag(0x6B);
        let expanded = path
            .first()
            .filter(|&&hd| {
                ty_alpha.lookup(hd).is_none()
                    && !has_local_binding(hd, local_env)
                    && !local_env.top_non_local.contains(&hd)
            })
            .and_then(|hd| local_env.unit_aliases.get(hd));
        if let Some(up) = expanded {
            let rest = &path[1..];
            let total = up.len().saturating_add(rest.len());
            h.write_u64(u64::try_from(total).unwrap_or(u64::MAX));
            for &s in up {
                h.write_str(interner.resolve_or_empty(s));
            }
            for &s in rest {
                h.write_str(interner.resolve_or_empty(s));
            }
        } else {
            hash_sym_slice(path, interner, h);
        }
    }
}
