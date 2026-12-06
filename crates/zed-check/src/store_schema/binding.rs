//! Bidirectional `with store(...)` binding contract checker, lossless codec
//! enforcement, `#transactional`-only `#collision` discharge, partial morphism
//! elaboration (`K ->? V`), and non-propagation rule (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::{TypeArena, TypeId};

use crate::facet::ProofGrade;
use crate::ports::{Commutes, PortCommitStrength};

use super::types::{
    CheckedStoreBinding, StoreAccessMode, StoreBackendKind, StoreBindingSpec, StoreBoundaryMeta,
    StoreColumnSpec, StoreDriftCheckMode, ValidatedStoreSchema, sym_name,
};
use super::validate::validate_store_schema;
use super::{E_STORE_BINDING_CONTRACT, E_STORE_COLLISION_DISALLOWED, E_STORE_SUBTYPE_MISMATCH};

/// Validates a typed `with store(...)` binding, enforcing:
/// - compile-time pinned schema validity,
/// - mandatory lossless `Codec` for read-write `store(file(...))` bindings,
/// - `#transactional`-only `#collision` discharge,
/// - bidirectional subtyping (`StoreRow <: ProgramRow` on read; `ProgramRow <: StoreRequiredCols`
///   on write),
/// - partial morphism elaboration (`K ->? V`) and store boundary metadata.
pub fn check_store_binding(
    binding: &StoreBindingSpec,
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> Result<CheckedStoreBinding, Vec<DiagDoc>> {
    let validated = validate_store_schema(&binding.schema, arena, interner)?;
    let mut diags = Vec::new();
    let bname = sym_name(interner, binding.binding_name).to_owned();

    check_file_codec_requirement(binding, &bname, &mut diags);
    check_collision_discharge_rule(binding, &validated, &bname, &mut diags);
    check_bidirectional_subtyping(binding, &validated, arena, interner, &bname, &mut diags);

    if !diags.is_empty() {
        return Err(diags);
    }

    let (key_type, row_type, elaborated_type) =
        elaborate_store_morphism(&validated, &binding.program_columns, arena, interner);
    let miss_atom = interner.intern("notFound");
    let drift_check_grade = match binding.drift_check {
        StoreDriftCheckMode::Enforced => ProofGrade::Proved,
        StoreDriftCheckMode::OffAssumed => ProofGrade::Assumed,
    };

    Ok(CheckedStoreBinding {
        binding_name: binding.binding_name,
        schema: validated,
        elaborated_type,
        key_type,
        row_type,
        boundary: StoreBoundaryMeta {
            stops_fusion: true,
            stops_erasure: true,
            stops_retention: true,
            propagates_to_derived: false,
            commutes: Commutes::DistinctKeys,
            miss_atom,
        },
        drift_check_grade,
        access_mode: binding.access_mode,
        commit_mode: binding.commit_mode,
    })
}

/// Enforces `design/03-06 §6.8` rule 2: the `store` facet never implicitly
/// propagates from `source` to a derived collection `derived_name`.
pub fn check_store_no_propagation(
    source: &CheckedStoreBinding,
    derived_name: SymId,
    claims_inherited_store: bool,
    span: Span,
    interner: &Interner,
) -> Result<(), Box<DiagDoc>> {
    if !claims_inherited_store {
        return Ok(());
    }
    let src_name = sym_name(interner, source.binding_name);
    let dst_name = sym_name(interner, derived_name);
    Err(Box::new(
        DiagDoc::error(
            E_STORE_BINDING_CONTRACT,
            span,
            format!(
                "derived collection `{dst_name}` cannot inherit `with store(...)` from `{src_name}`"
            ),
        )
        .with_note("attach an explicit `with store(...)` binding if persistence is intended; derived collections are ordinary in-memory values (`design/03-06 §6.8`)"),
    ))
}

fn check_file_codec_requirement(binding: &StoreBindingSpec, bname: &str, diags: &mut Vec<DiagDoc>) {
    if binding.schema.kind != StoreBackendKind::File
        || binding.access_mode != StoreAccessMode::ReadWrite
    {
        return;
    }
    match binding.file_codec {
        Some(class) if class.is_lossless() => {}
        Some(lossy) => {
            diags.push(
                DiagDoc::error(
                    E_STORE_BINDING_CONTRACT,
                    binding.span,
                    format!(
                        "read-write file store `{bname}` cannot use lossy codec `{}`",
                        lossy.as_surface_name()
                    ),
                )
                .with_note("read-write `store(file(path, format))` bindings require a lossless `Codec` or `CanonicalCodec` (`design/03-06 §6.8`)"),
            );
        }
        None => {
            diags.push(
                DiagDoc::error(
                    E_STORE_BINDING_CONTRACT,
                    binding.span,
                    format!("read-write file store `{bname}` requires an explicit lossless `Codec`"),
                )
                .with_note("supply a lossless `Codec` or `CanonicalCodec` for read-write `store(file(path, format))` (`design/03-06 §6.8`)"),
            );
        }
    }
}

fn check_collision_discharge_rule(
    binding: &StoreBindingSpec,
    validated: &ValidatedStoreSchema,
    bname: &str,
    diags: &mut Vec<DiagDoc>,
) {
    if !binding.uses_collision_discharge {
        return;
    }
    if validated.raw.commit_strength != PortCommitStrength::Transactional {
        diags.push(
            DiagDoc::error(
                E_STORE_COLLISION_DISALLOWED,
                binding.span,
                format!(
                    "unique-constraint `#collision` discharge on store `{bname}` requires `#transactional` commit strength (found `{:?}`)",
                    validated.raw.commit_strength
                ),
            )
            .with_note("`#collision` discharge is disallowed under `#raw` and `#idempotent` stores (`design/03-06 §6.8`)"),
        );
        return;
    }
    if !binding.collision_handled {
        diags.push(
            DiagDoc::error(
                E_STORE_COLLISION_DISALLOWED,
                binding.span,
                format!(
                    "store `{bname}` may emit `#collision` on unique constraint violation, but `#collision` is neither handled nor declared"
                ),
            )
            .with_note("handle `#collision` with `else #collision -> ...` or include `| #collision` in the return type"),
        );
    }
}

fn check_bidirectional_subtyping(
    binding: &StoreBindingSpec,
    validated: &ValidatedStoreSchema,
    arena: &TypeArena,
    interner: &Interner,
    bname: &str,
    diags: &mut Vec<DiagDoc>,
) {
    let mut prog_seen = FastHashMap::default();
    for (idx, pcol) in binding.program_columns.iter().enumerate() {
        let cname = sym_name(interner, pcol.name);
        if prog_seen.insert(pcol.name, idx).is_some() {
            diags.push(DiagDoc::error(
                E_STORE_SUBTYPE_MISMATCH,
                pcol.span,
                format!("duplicate program column `{cname}` in store binding `{bname}`"),
            ));
            continue;
        }
        let Some(scol) = validated.column(pcol.name) else {
            diags.push(DiagDoc::error(
                E_STORE_SUBTYPE_MISMATCH,
                pcol.span,
                format!(
                    "program column `{cname}` on `{bname}` does not exist in pinned store schema"
                ),
            ));
            continue;
        };
        check_read_col_compat(cname, pcol, scol, arena, bname, diags);
        if binding.access_mode == StoreAccessMode::ReadWrite {
            check_write_col_compat(cname, pcol, scol, arena, bname, diags);
        }
    }

    if binding.access_mode == StoreAccessMode::ReadWrite {
        for scol in &validated.raw.columns {
            if scol.is_required_for_write() && !prog_seen.contains_key(&scol.name) {
                let cname = sym_name(interner, scol.name);
                diags.push(DiagDoc::error(
                    E_STORE_SUBTYPE_MISMATCH,
                    binding.span,
                    format!(
                        "read-write store binding `{bname}` omits required NOT NULL column `{cname}` (no default)"
                    ),
                ));
            }
        }
    }
}

fn check_read_col_compat(
    cname: &str,
    pcol: &StoreColumnSpec,
    scol: &StoreColumnSpec,
    arena: &TypeArena,
    bname: &str,
    diags: &mut Vec<DiagDoc>,
) {
    if !scol.field_type.is_subtype_of(pcol.field_type, arena) {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "read subtype mismatch on `{bname}.{cname}`: store `{:?}` is not a subtype of program `{:?}`",
                scol.field_type, pcol.field_type
            ),
        ));
    }
    if scol.nullable && !pcol.nullable {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "read nullability mismatch on `{bname}.{cname}`: store column is NULLABLE but program requires NOT NULL"
            ),
        ));
    }
    if pcol.unique && !scol.unique {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "unique requirement mismatch on `{bname}.{cname}`: program requires UNIQUE but pinned store schema is non-unique"
            ),
        ));
    }
}

fn check_write_col_compat(
    cname: &str,
    pcol: &StoreColumnSpec,
    scol: &StoreColumnSpec,
    arena: &TypeArena,
    bname: &str,
    diags: &mut Vec<DiagDoc>,
) {
    if !pcol.field_type.is_subtype_of(scol.field_type, arena) {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "write subtype mismatch on `{bname}.{cname}`: program `{:?}` is not a subtype of store `{:?}`",
                pcol.field_type, scol.field_type
            ),
        ));
    }
    if pcol.nullable && !scol.nullable {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "write nullability mismatch on `{bname}.{cname}`: program permits NULL but store column is NOT NULL"
            ),
        ));
    }
    if scol.is_required_for_write() && !pcol.is_required_for_write() {
        diags.push(DiagDoc::error(
            E_STORE_SUBTYPE_MISMATCH,
            pcol.span,
            format!(
                "write requirement mismatch on `{bname}.{cname}`: store column is NOT NULL without default"
            ),
        ));
    }
}

fn elaborate_store_morphism(
    validated: &ValidatedStoreSchema,
    program_cols: &[StoreColumnSpec],
    arena: &mut TypeArena,
    interner: &mut Interner,
) -> (TypeId, TypeId, TypeId) {
    let key_type = if validated.pk_indices.len() == 1 {
        validated.raw.columns[validated.pk_indices[0]]
            .field_type
            .lower_to_type_id(arena)
    } else {
        let mut elems = Vec::with_capacity(validated.pk_indices.len());
        for &idx in &validated.pk_indices {
            elems.push(
                validated.raw.columns[idx]
                    .field_type
                    .lower_to_type_id(arena),
            );
        }
        arena.tuple(elems)
    };

    let none_atom = arena.atom(interner.intern("none"));
    let source_cols = if program_cols.is_empty() {
        &validated.raw.columns[..]
    } else {
        program_cols
    };
    let mut fields = Vec::with_capacity(source_cols.len());
    for col in source_cols {
        let base_ty = col.field_type.lower_to_type_id(arena);
        let field_ty = if col.nullable {
            arena.union([base_ty, none_atom])
        } else {
            base_ty
        };
        fields.push((col.name, field_ty));
    }
    let row_type = arena.closed_record(fields);
    let elaborated = arena.morphism(key_type, row_type, true);
    (key_type, row_type, elaborated)
}
