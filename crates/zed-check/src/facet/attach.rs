//! Facet attachment validation, curried function-result forwarding (§2.3.2),
//! duplicate/derived conflict protection (§2.3.3), `@export` repeatable set
//! validation, and `without` removal checks (§2.3.5).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::Span;
use zed_types::{
    AttachOutcome, FacetArg, FacetAttachment, FacetError, FacetId, FacetRegistry, FacetSet,
    FacetTarget, RepeatablePairValidator, TypeArena, TypeChangeKind, TypeId, TypeNode,
};

use super::{E_FACET_DUPLICATE_CONFLICT, E_FACET_INVALID_TARGET, E_FACET_INVALID_WITHOUT};

/// Resolved attachment destination produced by [`validate_and_resolve_attachment`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AttachmentResolution {
    /// Fact attaches directly to the written target category (e.g. `@taint` or `@cost` on a function).
    Direct {
        /// Accepted target category.
        target: FacetTarget,
    },
    /// Fact written before a function declaration forwarded across curried `Fn`
    /// results to the first result accepting it (never into any parameter) (`design/04-04 §2.3.2`).
    ForwardedToResult {
        /// Number of curried `TypeNode::Fn` arrows traversed (`>= 1`).
        curried_depth: usize,
        /// Final non-function result [`TypeId`] receiving the fact.
        result_type: TypeId,
    },
}

/// Validates target-category compatibility and resolves function-result forwarding
/// across curried arrows (`design/04-04 §2.3.2`).
pub fn validate_and_resolve_attachment(
    reg: &FacetRegistry,
    arena: &TypeArena,
    facet_id: FacetId,
    written_target: FacetTarget,
    target_ty: Option<TypeId>,
    span: Span,
) -> Result<AttachmentResolution, Box<DiagDoc>> {
    let Some(def) = reg.get_by_id(facet_id) else {
        return Err(Box::new(DiagDoc::error(
            E_FACET_INVALID_TARGET,
            span,
            format!("unknown facet `{facet_id}`"),
        )));
    };
    if !written_target.is_empty() && def.targets.contains(written_target) {
        return Ok(AttachmentResolution::Direct {
            target: written_target,
        });
    }
    if written_target == FacetTarget::FUNCTION
        && def
            .targets
            .intersects(FacetTarget::TYPE.union(FacetTarget::VALUE))
        && let Some(mut cur_ty) = target_ty
    {
        let mut depth = 0usize;
        while let Some(TypeNode::Fn { ret, .. }) = arena.get(cur_ty) {
            cur_ty = *ret;
            depth += 1;
        }
        if depth > 0 {
            return Ok(AttachmentResolution::ForwardedToResult {
                curried_depth: depth,
                result_type: cur_ty,
            });
        }
    }
    Err(Box::new(
        DiagDoc::error(
            E_FACET_INVALID_TARGET,
            span,
            format!(
                "facet `{}` cannot attach to `{}` target (allowed: `{}`)",
                def.name,
                written_target.display_list(),
                def.targets.display_list()
            ),
        )
        .with_note(format!(
            "allowed targets for `{}`: {}; written target: {}",
            def.name,
            def.targets.display_list(),
            written_target.display_list()
        )),
    ))
}

/// Applies an evaluation-attached facet's `typeChange` transform (`design/04-04 §2.3.1`).
#[must_use]
pub fn apply_type_change(
    arena: &mut TypeArena,
    interner: &mut Interner,
    result_ty: TypeId,
    type_change: &TypeChangeKind,
) -> TypeId {
    match type_change {
        TypeChangeKind::Identity => result_ty,
        TypeChangeKind::UnionAtom(atom_name) => {
            let sym = interner.intern(atom_name);
            let atom_ty = arena.atom(sym);
            arena.union([result_ty, atom_ty])
        }
    }
}

/// Target site metadata passed to [`attach_checked_with_validator`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttachmentSite {
    /// Target category where the fact was syntactically written.
    pub written_target: FacetTarget,
    /// Optional resolved type at the target site (used for curried result forwarding).
    pub target_ty: Option<TypeId>,
    /// Source span for diagnostics.
    pub span: Span,
}

/// Validates target compatibility, attaches `att` into `set`, and surfaces
/// rich duplicate/derived-fact conflict diagnostics (`design/04-04 §2.3.2`–`§2.3.3`).
pub fn attach_checked(
    reg: &FacetRegistry,
    arena: &TypeArena,
    set: &mut FacetSet,
    att: FacetAttachment,
    written_target: FacetTarget,
    target_ty: Option<TypeId>,
    span: Span,
) -> Result<(AttachmentResolution, AttachOutcome), Box<DiagDoc>> {
    attach_checked_with_validator(
        reg,
        arena,
        set,
        att,
        AttachmentSite {
            written_target,
            target_ty,
            span,
        },
        None,
    )
}

/// Like [`attach_checked`], with an optional repeatable-pair validator for
/// repeatable facts such as `@export` (`design/04-04 §2.3.3`).
pub fn attach_checked_with_validator(
    reg: &FacetRegistry,
    arena: &TypeArena,
    set: &mut FacetSet,
    att: FacetAttachment,
    site: AttachmentSite,
    validator: Option<RepeatablePairValidator>,
) -> Result<(AttachmentResolution, AttachOutcome), Box<DiagDoc>> {
    let span = site.span;
    let resolution = validate_and_resolve_attachment(
        reg,
        arena,
        att.facet_id,
        site.written_target,
        site.target_ty,
        span,
    )?;
    match set.attach(reg, att, validator) {
        Ok(outcome) => Ok((resolution, outcome)),
        Err(FacetError::ContradictoryAttachment {
            facet_name,
            existing,
            incoming,
            existing_derived,
            first_site,
            ..
        }) => {
            let mut doc = DiagDoc::error(
                E_FACET_DUPLICATE_CONFLICT,
                span,
                format!(
                    "conflicting `{facet_name}` fact: cannot attach `{incoming}` where `{existing}` is already carried"
                ),
            );
            if existing_derived {
                doc = doc.with_note(format!(
                    "existing `{facet_name}({existing})` was derived from operands; `with` checks equality rather than overwriting"
                ));
                if facet_name == "units" {
                    doc = doc.with_note(format!(
                        "consider converting explicitly via `.to({incoming})`"
                    ));
                }
            } else if let Some(first) = first_site {
                doc = doc.with_note(format!(
                    "first `{facet_name}({existing})` fact attached at site #{first}"
                ));
            }
            Err(Box::new(doc))
        }
        Err(other) => Err(Box::new(DiagDoc::error(
            E_FACET_DUPLICATE_CONFLICT,
            span,
            other.to_string(),
        ))),
    }
}

/// Validates and applies `without facet_id(exact_arg)` on `set`, enforcing all
/// three normative rules from `design/04-04 §2.3.5`.
pub fn apply_without_checked(
    reg: &FacetRegistry,
    set: &mut FacetSet,
    facet_id: FacetId,
    exact_arg: &FacetArg,
    on_type: bool,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    set.remove_without(reg, facet_id, exact_arg, on_type)
        .map_err(|err| {
            Box::new(DiagDoc::error(
                E_FACET_INVALID_WITHOUT,
                span,
                err.to_string(),
            ))
        })
}

/// One `@export(...)` entry on a declaration (`design/04-04 §2.3.3`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExportEntry {
    /// Exported foreign/C symbol name.
    pub symbol: String,
    /// Optional ABI/resolution qualifier (e.g. `"c"` or monomorphized signature).
    pub abi: String,
}

/// Validates an unordered repeatable `@export` set in `O(m)` time:
/// identical duplicates collapse idempotently, while two distinct `@export`
/// facts claiming the same exported symbol are rejected as a contradictory pair
/// (`design/04-04 §2.3.3`).
pub fn validate_export_repeatable_set(
    entries: &[ExportEntry],
    span: Span,
) -> Result<Vec<ExportEntry>, Box<DiagDoc>> {
    let mut seen_exact: FastHashSet<&ExportEntry> = FastHashSet::default();
    let mut seen_symbols: FastHashSet<&str> = FastHashSet::default();
    let mut out = Vec::with_capacity(entries.len());
    for entry in entries {
        if !seen_exact.insert(entry) {
            continue;
        }
        if !seen_symbols.insert(entry.symbol.as_str()) {
            return Err(Box::new(
                DiagDoc::error(
                    E_FACET_DUPLICATE_CONFLICT,
                    span,
                    format!(
                        "contradictory `@export` facts: symbol `{}` is exported more than once with conflicting resolutions",
                        entry.symbol
                    ),
                )
                .with_note("each distinct `@export` on a declaration must export a unique target symbol"),
            ));
        }
        out.push(entry.clone());
    }
    out.sort();
    Ok(out)
}
