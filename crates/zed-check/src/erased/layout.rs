//! Post-erasure runtime memory layout planning (`0` bytes for `@erased`) and
//! `@erased` abstract interface-predicate conformance verification.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Type, TypeId};

use super::model::{
    ErasedInterfaceSpec, ErasedLayoutField, ErasedLayoutPlan, ErasedProviderSpec, ErasedRefusal,
};
use super::walk::sym_str;

/// Builds a post-erasure [`ErasedLayoutPlan`] guaranteeing every `@erased` field
/// contributes exactly `0` runtime bytes and `None` runtime offset, and that
/// [`ErasedLayoutPlan::runtime_layout_digest`] depends solely on runtime fields.
#[must_use]
pub fn build_erased_layout_plan(
    struct_name: SymId,
    fields: &[(
        SymId,
        bool, /* is_erased */
        bool, /* is_local */
        u64,  /* runtime_bytes */
    )],
    interner: &Interner,
) -> ErasedLayoutPlan {
    let mut out_fields = Vec::with_capacity(fields.len());
    let mut runtime_fields = Vec::new();
    let mut erased_fields = Vec::new();
    let mut offset = 0u64;

    for &(name, is_erased, is_local, raw_bytes) in fields {
        if is_erased {
            erased_fields.push(name);
            out_fields.push(ErasedLayoutField {
                name,
                is_erased: true,
                is_local,
                runtime_bytes: 0,
                runtime_offset: None,
            });
        } else {
            runtime_fields.push(name);
            let field_offset = offset;
            offset = offset.saturating_add(raw_bytes);
            out_fields.push(ErasedLayoutField {
                name,
                is_erased: false,
                is_local,
                runtime_bytes: raw_bytes,
                runtime_offset: Some(field_offset),
            });
        }
    }

    let runtime_layout_digest =
        ErasedLayoutPlan::compute_runtime_digest(struct_name, &out_fields, interner);
    ErasedLayoutPlan {
        struct_name,
        fields: out_fields,
        runtime_fields,
        erased_fields,
        total_runtime_bytes: offset,
        erased_runtime_bytes: 0,
        runtime_layout_digest,
    }
}

/// Filters an arbitrary `(field_name, payload)` slice down to runtime-only
/// fields according to `plan`, stripping all `@erased` entries prior to
/// `ResidualZir`, `@noalloc`, `@preallocated`, and `@cost` accounting.
#[must_use]
pub fn filter_runtime_fields<T: Clone>(
    plan: &ErasedLayoutPlan,
    fields: &[(SymId, T)],
) -> Vec<(SymId, T)> {
    let erased_set: FastHashSet<SymId> = plan.erased_fields.iter().copied().collect();
    fields
        .iter()
        .filter(|(name, _)| !erased_set.contains(name))
        .cloned()
        .collect()
}

/// Checks that `provider` satisfies every runtime member, pure `@erased`
/// abstract specification predicate, and abstract `law` obligation of `iface`.
///
/// # Errors
/// Returns all [`ErasedRefusal::InterfaceViolation`] / [`ErasedRefusal::ImpureExpr`]
/// findings when conformance fails.
pub fn check_erased_interface_conformance(
    iface: &ErasedInterfaceSpec,
    provider: &ErasedProviderSpec,
    interner: &Interner,
) -> Result<(), Vec<ErasedRefusal>> {
    let mut refusals = Vec::new();
    let iface_name = sym_str(interner, iface.name);
    let prov_name = sym_str(interner, provider.name);

    let rt_set: FastHashSet<SymId> = provider.runtime_members.iter().copied().collect();
    for &req in &iface.runtime_members {
        if !rt_set.contains(&req) {
            refusals.push(ErasedRefusal::InterfaceViolation {
                span: provider.span,
                detail: format!(
                    "provider `{prov_name}` is missing runtime member `{}` required by interface `{iface_name}`",
                    sym_str(interner, req)
                ),
            });
        }
    }

    let mut pred_map: FastHashMap<SymId, (bool, Span)> = FastHashMap::default();
    for &(n, pure, sp) in &provider.erased_predicate_impls {
        if let Some((prev_pure, prev_sp)) = pred_map.get_mut(&n) {
            refusals.push(ErasedRefusal::InterfaceViolation {
                span: sp,
                detail: format!(
                    "provider `{prov_name}` defines duplicate `@erased` predicate `{}` for interface `{iface_name}`",
                    sym_str(interner, n)
                ),
            });
            if !pure {
                *prev_pure = false;
                *prev_sp = sp;
            }
        } else {
            pred_map.insert(n, (pure, sp));
        }
    }
    for pred in &iface.erased_predicates {
        let pname = sym_str(interner, pred.name);
        match pred_map.get(&pred.name) {
            None => refusals.push(ErasedRefusal::InterfaceViolation {
                span: provider.span,
                detail: format!(
                    "provider `{prov_name}` is missing `@erased` abstract predicate `{pname}` required by interface `{iface_name}`"
                ),
            }),
            Some(&(false, sp)) => refusals.push(ErasedRefusal::ImpureExpr {
                span: sp,
                construct: format!("impure `@erased` predicate `{prov_name}.{pname}`"),
            }),
            Some(&(true, _)) => {}
        }
    }

    let proved_set: FastHashSet<zed_hash::Digest> = provider.proved_laws.iter().copied().collect();
    for (law_name, law_digest) in &iface.law_obligations {
        if !proved_set.contains(law_digest) {
            refusals.push(ErasedRefusal::InterfaceViolation {
                span: provider.span,
                detail: format!(
                    "provider `{prov_name}` has not discharged interface law `{law_name}` of `{iface_name}`"
                ),
            });
        }
    }

    if refusals.is_empty() {
        Ok(())
    } else {
        Err(refusals)
    }
}

pub(super) fn estimate_runtime_type_bytes(
    ast: &AstArena,
    ty_id: TypeId,
    interner: &Interner,
) -> u64 {
    match ast.ty(ty_id) {
        Some(Type::Name(path)) => match path.last().map(|&s| sym_str(interner, s)) {
            Some("bool" | "u8" | "i8") => 1,
            Some("u16" | "i16" | "f16" | "bf16") => 2,
            Some("u32" | "i32" | "f32") => 4,
            Some("int" | "u64" | "i64" | "f64") => 8,
            _ => 8,
        },
        Some(Type::Array(_) | Type::Tuple(_) | Type::Record(_)) => 16,
        _ => 8,
    }
}

pub(super) fn render_type_brief(ast: &AstArena, mut ty_id: TypeId, interner: &Interner) -> String {
    let mut array_depth = 0usize;
    while let Some(Type::Array(elem)) = ast.ty(ty_id) {
        array_depth += 1;
        ty_id = *elem;
    }
    let base = match ast.ty(ty_id) {
        Some(Type::Name(path)) => path
            .last()
            .map_or("_", |&s| sym_str(interner, s))
            .to_owned(),
        Some(Type::Tuple(elems)) => format!("tuple({})", elems.len()),
        _ => "type".to_owned(),
    };
    if array_depth == 0 {
        return base;
    }
    let mut out = String::with_capacity(base.len() + array_depth * 2);
    for _ in 0..array_depth {
        out.push('[');
    }
    out.push_str(&base);
    for _ in 0..array_depth {
        out.push(']');
    }
    out
}
