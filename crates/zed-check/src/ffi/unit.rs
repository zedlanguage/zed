//! Strictly iterative `O(|AST|)` parsed-unit auditor for `@foreign struct`,
//! `@foreign("lib", "sym")`, and `@export("c", ...)` declarations
//! (`design/05-06 §§1-4, 9`, `design/04-06 §5`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;

use zed_diag::DiagDoc;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, StructField};

use super::FFI_STRUCT_HASH_DOMAIN;
use super::model::{FfiTargetAbi, FfiViolation};
use super::represent::align_up_checked;
use super::struct_layout::StructLayoutCursor;
use super::unit_decls::{audit_export_decl, audit_foreign_decl, populate_export_plain_structs};
use super::unit_fields::{
    AstPlaceMeta, AstStructAccum, ast_bitfield_max_bits, collect_struct_deps,
    parse_field_layout_facets, place_ast_field_with_facets,
};
use super::unit_helpers::{
    AstLayoutCtx, ParsedStructAnnots, ast_type_c_layout, ast_type_has_secret_iter,
    parse_struct_annots,
};

/// Verified `@foreign struct` summary extracted from a parsed Zed unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedAstFfiStruct {
    /// Struct name.
    pub name: SymId,
    /// `true` iff this is a zero-field opaque handle (`@foreign struct Ring {}`).
    pub is_opaque: bool,
    /// Solved C ABI size in bytes (`0` for opaque handles).
    pub size: u64,
    /// Solved C ABI alignment in bytes.
    pub align: u64,
    /// Non-erased runtime field names with `(offset, size, align)`.
    pub runtime_fields: Vec<(SymId, u64, u64, u64)>,
    /// `@erased` ghost fields stripped to `0` runtime bytes.
    pub erased_fields: Vec<SymId>,
    /// Canonical BLAKE3 layout digest (strictly invariant under `@erased` changes).
    pub layout_digest: Digest,
}

/// Complete FFI audit report for a parsed Zed compilation unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiUnitReport {
    /// Target psABI used during verification.
    pub target: FfiTargetAbi,
    /// Verified `@foreign struct` layouts.
    pub verified_structs: Vec<VerifiedAstFfiStruct>,
    /// Verified `@foreign("lib", "sym")` import declaration names.
    pub verified_imports: Vec<SymId>,
    /// Verified `@export("c", ...)` export declaration names.
    pub verified_exports: Vec<SymId>,
    /// Structured fail-closed violations (`E_FFI_*`).
    pub violations: Vec<FfiViolation>,
    struct_metrics: FastHashMap<SymId, (u64, u64)>,
    import_set: FastHashSet<SymId>,
    export_set: FastHashSet<SymId>,
    erased_lookup: FastHashSet<(SymId, SymId)>,
}

impl FfiUnitReport {
    /// Returns `true` iff zero FFI violations were detected.
    #[inline]
    #[must_use]
    pub fn is_ok(&self) -> bool {
        self.violations.is_empty()
    }

    /// Renders every violation as a structured [`DiagDoc`] with verified repairs.
    #[must_use]
    pub fn diagnostics(&self) -> Vec<DiagDoc> {
        self.violations.iter().map(FfiViolation::to_diag).collect()
    }

    /// `O(1)` zero-allocation query returning `(size, align)` for a verified `@foreign struct`.
    #[inline]
    #[must_use]
    pub fn struct_size_align(&self, name: SymId) -> Option<(u64, u64)> {
        self.struct_metrics.get(&name).copied()
    }

    /// `O(1)` zero-allocation query returning `true` iff `name` is a verified `@foreign` import.
    #[inline]
    #[must_use]
    pub fn is_verified_import(&self, name: SymId) -> bool {
        self.import_set.contains(&name)
    }

    /// `O(1)` zero-allocation query returning `true` iff `name` is a verified `@export("c")` symbol.
    #[inline]
    #[must_use]
    pub fn is_verified_export(&self, name: SymId) -> bool {
        self.export_set.contains(&name)
    }

    /// `O(1)` zero-allocation query returning `true` iff `(struct_name, field_name)` was stripped via `@erased`.
    #[inline]
    #[must_use]
    pub fn is_struct_field_erased(&self, struct_name: SymId, field_name: SymId) -> bool {
        self.erased_lookup.contains(&(struct_name, field_name))
    }
}

pub(super) struct UnitAuditState<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) interner: &'a Interner,
    pub(super) target: FfiTargetAbi,
    pub(super) verified_structs: Vec<VerifiedAstFfiStruct>,
    pub(super) verified_imports: Vec<SymId>,
    pub(super) verified_exports: Vec<SymId>,
    pub(super) violations: Vec<FfiViolation>,
    pub(super) struct_metrics: FastHashMap<SymId, (u64, u64)>,
    pub(super) export_struct_metrics: FastHashMap<SymId, (u64, u64)>,
    pub(super) opaque_structs: FastHashSet<SymId>,
    pub(super) erased_lookup: FastHashSet<(SymId, SymId)>,
}

/// Runs the strictly iterative `O(|AST|)` FFI audit over all `@foreign` and
/// `@export("c")` declarations in `top_decls`.
#[must_use]
pub fn check_unit_ffi(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    target: FfiTargetAbi,
) -> FfiUnitReport {
    let mut st = UnitAuditState {
        ast,
        interner,
        target,
        verified_structs: Vec::new(),
        verified_imports: Vec::new(),
        verified_exports: Vec::new(),
        violations: Vec::new(),
        struct_metrics: FastHashMap::default(),
        export_struct_metrics: FastHashMap::default(),
        opaque_structs: FastHashSet::default(),
        erased_lookup: FastHashSet::default(),
    };

    let mut foreign_structs: Vec<(SymId, &[StructField], ParsedStructAnnots, Span)> = Vec::new();
    for &did in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ast, did);
        if let Some(Decl::Struct { name, fields, .. }) = ast.decl(inner_id) {
            let parsed = parse_struct_annots(ast, &annots, interner, &mut st.violations);
            if parsed.is_foreign {
                let span = ast.decl_span(inner_id).unwrap_or_else(Span::synthetic);
                if fields.is_empty() {
                    audit_foreign_struct(&mut st, *name, fields, &parsed, span);
                } else {
                    foreign_structs.push((*name, fields, parsed, span));
                }
            }
        }
    }
    audit_foreign_structs_topo(&mut st, &foreign_structs);
    populate_export_plain_structs(&mut st, top_decls);

    for &did in top_decls {
        let (annots, inner_id) = unwrap_decl_annots(ast, did);
        let foreign_annot = annots
            .iter()
            .find(|a| interner.resolve(a.name) == Some("foreign"));
        let export_annot = annots
            .iter()
            .find(|a| interner.resolve(a.name) == Some("export"));
        let is_cryptosafe = annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("cryptosafe"));
        let is_declassified = annots
            .iter()
            .any(|a| interner.resolve(a.name) == Some("declassify"));

        if let Some(fa) = foreign_annot {
            audit_foreign_decl(&mut st, fa, inner_id, is_cryptosafe, is_declassified);
        }
        if let Some(ea) = export_annot {
            audit_export_decl(&mut st, ea, inner_id, is_declassified);
        }
    }

    let import_set = st.verified_imports.iter().copied().collect();
    let export_set = st.verified_exports.iter().copied().collect();
    FfiUnitReport {
        target,
        verified_structs: st.verified_structs,
        verified_imports: st.verified_imports,
        verified_exports: st.verified_exports,
        violations: st.violations,
        struct_metrics: st.struct_metrics,
        import_set,
        export_set,
        erased_lookup: st.erased_lookup,
    }
}

fn unwrap_decl_annots(ast: &AstArena, mut did: DeclId) -> (Vec<Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = ast.decl(did) {
        annots.extend(a.iter().cloned());
        did = *decl;
    }
    (annots, did)
}

fn audit_foreign_structs_topo(
    st: &mut UnitAuditState<'_>,
    structs: &[(SymId, &[StructField], ParsedStructAnnots, Span)],
) {
    let idx_of: FastHashMap<SymId, usize> = structs
        .iter()
        .enumerate()
        .map(|(i, (n, ..))| (*n, i))
        .collect();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); structs.len()];
    let mut in_deg: Vec<usize> = vec![0; structs.len()];
    for (idx, (_, fields, parsed, _)) in structs.iter().enumerate() {
        let deps = collect_struct_deps(st.ast, fields, parsed, &idx_of);
        in_deg[idx] = deps.len();
        for dep in deps {
            dependents[dep].push(idx);
        }
    }
    let mut ready: VecDeque<usize> = in_deg
        .iter()
        .enumerate()
        .filter(|&(_, &d)| d == 0)
        .map(|(i, _)| i)
        .collect();
    let mut visited = vec![false; structs.len()];
    while let Some(idx) = ready.pop_front() {
        visited[idx] = true;
        let (name, fields, parsed, span) = &structs[idx];
        audit_foreign_struct(st, *name, fields, parsed, *span);
        for &next in &dependents[idx] {
            in_deg[next] -= 1;
            if in_deg[next] == 0 {
                ready.push_back(next);
            }
        }
    }
    for (idx, (name, fields, parsed, span)) in structs.iter().enumerate() {
        if !visited[idx] {
            audit_foreign_struct(st, *name, fields, parsed, *span);
        }
    }
}

fn audit_foreign_struct(
    st: &mut UnitAuditState<'_>,
    name: SymId,
    fields: &[StructField],
    parsed: &ParsedStructAnnots,
    span: Span,
) {
    let sname = st.interner.resolve(name).unwrap_or("struct");
    if !validate_ast_struct_attrs(parsed, sname, span, &mut st.violations) {
        return;
    }
    let mut acc = AstStructAccum {
        cursor: StructLayoutCursor::new(st.target, parsed.pack),
        runtime_fields: Vec::new(),
        erased_fields: Vec::new(),
        seen_fields: FastHashSet::default(),
    };
    let before_errs = st.violations.len();
    for f in fields {
        audit_ast_struct_field(st, name, sname, f, parsed, &mut acc);
    }
    if st.violations.len() != before_errs {
        return;
    }
    finalize_ast_struct(st, name, sname, parsed, span, acc);
}

fn audit_ast_struct_field(
    st: &mut UnitAuditState<'_>,
    struct_name: SymId,
    sname: &str,
    field: &StructField,
    parsed: &ParsedStructAnnots,
    acc: &mut AstStructAccum,
) {
    let StructField::Typed {
        name: fname,
        ty,
        span: fspan,
        ..
    } = field
    else {
        return;
    };
    if !acc.seen_fields.insert(*fname) {
        let ftxt = st.interner.resolve(*fname).unwrap_or("field");
        st.violations.push(FfiViolation::InvalidAttr {
            span: *fspan,
            detail: format!("duplicate field `{ftxt}` in `@foreign struct {sname}`"),
        });
        return;
    }
    if parsed.erased_fields.contains(fname) {
        acc.erased_fields.push(*fname);
        st.erased_lookup.insert((struct_name, *fname));
        return;
    }
    if ast_type_has_secret_iter(st.ast, *ty, st.interner) {
        let ftxt = st.interner.resolve(*fname).unwrap_or("field");
        st.violations.push(FfiViolation::SecretLeak {
            span: *fspan,
            detail: format!("`#secret` field `{sname}.{ftxt}` cannot appear in `@foreign struct`"),
            repair_snippet: Some(format!("@erased({ftxt})")),
        });
        return;
    }
    let layout_ctx = AstLayoutCtx {
        ast: st.ast,
        target: st.target,
        struct_layouts: &st.struct_metrics,
        opaque_structs: &st.opaque_structs,
        interner: st.interner,
        allow_lost_atom: false,
        allow_isolate_atoms: false,
        allow_arena_mode: false,
    };
    let ftxt = st.interner.resolve(*fname).unwrap_or("field");
    let ctx = format!("field `{sname}.{ftxt}`");
    let Some(facets) =
        parse_field_layout_facets(st.ast, *ty, st.interner, &ctx, *fspan, &mut st.violations)
    else {
        return;
    };
    let bitfield_max_bits = ast_bitfield_max_bits(st.ast, *ty, st.target, st.interner);
    match ast_type_c_layout(&layout_ctx, *ty, &ctx, *fspan) {
        Ok(size_align) => place_ast_field_with_facets(
            acc,
            *fname,
            size_align,
            facets,
            AstPlaceMeta {
                pack: parsed.pack,
                bitfield_max_bits,
                ctx: &ctx,
                span: *fspan,
            },
            &mut st.violations,
        ),
        Err(v) => st.violations.push(v),
    }
}

fn finalize_ast_struct(
    st: &mut UnitAuditState<'_>,
    name: SymId,
    sname: &str,
    parsed: &ParsedStructAnnots,
    span: Span,
    acc: AstStructAccum,
) {
    let is_opaque = acc.runtime_fields.is_empty() && acc.erased_fields.is_empty();
    let final_align = acc
        .cursor
        .max_align
        .max(u64::from(parsed.min_align.unwrap_or(1)));
    let total_size = if is_opaque {
        st.opaque_structs.insert(name);
        0
    } else {
        let Some(sz) = align_up_checked(acc.cursor.cur_offset, final_align) else {
            st.violations.push(FfiViolation::SizeOverflow {
                span,
                detail: format!("total size overflow on `@foreign struct {sname}`"),
            });
            return;
        };
        st.struct_metrics.insert(name, (sz, final_align));
        sz
    };
    let layout_digest = hash_ast_ffi_struct(
        name,
        st.target,
        total_size,
        final_align,
        &acc.runtime_fields,
        st.interner,
    );
    st.verified_structs.push(VerifiedAstFfiStruct {
        name,
        is_opaque,
        size: total_size,
        align: final_align,
        runtime_fields: acc.runtime_fields,
        erased_fields: acc.erased_fields,
        layout_digest,
    });
}

fn validate_ast_struct_attrs(
    parsed: &ParsedStructAnnots,
    sname: &str,
    span: Span,
    violations: &mut Vec<FfiViolation>,
) -> bool {
    let mut ok = true;
    if parsed.has_layout_hint && !parsed.has_wire_layout {
        violations.push(FfiViolation::InvalidAttr {
            span,
            detail: format!(
                "`@foreign struct {sname}` attaches `@layout` hint without explicit FFI wire layout (`design/04-05 §8.4`)"
            ),
        });
        ok = false;
    }
    if let Some(p) = parsed.pack
        && (p == 0 || !p.is_power_of_two())
    {
        violations.push(FfiViolation::AlignmentMismatch {
            span,
            detail: format!("`@packed({p})` on `{sname}` must be a positive power of two"),
        });
        ok = false;
    }
    if let Some(a) = parsed.min_align
        && (a == 0 || !a.is_power_of_two())
    {
        violations.push(FfiViolation::AlignmentMismatch {
            span,
            detail: format!("`@align({a})` on `{sname}` must be a positive power of two"),
        });
        ok = false;
    }
    ok
}

fn hash_ast_ffi_struct(
    name: SymId,
    target: FfiTargetAbi,
    size: u64,
    align: u64,
    runtime_fields: &[(SymId, u64, u64, u64)],
    interner: &Interner,
) -> Digest {
    let mut h = Hasher::new(Domain::Type);
    h.write_str(FFI_STRUCT_HASH_DOMAIN);
    h.write_u8(target.tag());
    h.write_str(interner.resolve(name).unwrap_or("_"));
    h.write_u64(size);
    h.write_u64(align);
    h.write_u64(runtime_fields.len() as u64);
    for &(fname, off, sz, al) in runtime_fields {
        h.write_str(interner.resolve(fname).unwrap_or("_"));
        h.write_u64(off);
        h.write_u64(sz);
        h.write_u64(al);
    }
    h.finish()
}
