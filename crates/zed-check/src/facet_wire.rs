//! Production wiring of the facet checkers into unit checking (`design/04-04`):
//! physical/information units (`§4`), dependent tensor shapes (`§8.4`), taint
//! with `@sanitizer` (`§6`), and the families in `families` (order,
//! precision, approximation, `Fixed`/`Quant`, layout, linear algebra, and
//! division algebras).
//!
//! [`check_typed_unit_facets`] runs after type checking on both the
//! `check_unit` path and the staged compile path. A linear prescan
//! ([`scan_facet_use`]) skips each checker whose family the unit never
//! mentions. Taint always runs, because its sources (external reads) and
//! sinks (standard sink names) need no spelled facet. `@cryptosafe` secret
//! non-interference runs inside effect inference (`effects::infer_unit_effects`)
//! because it needs the effect table.

#![forbid(unsafe_code)]

mod families;
mod shapes;
mod units_lower;
mod user_eval;
mod user_facets;
mod user_flow;
mod user_spec;

use zed_diag::{DiagCode, DiagDoc};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId, Type, TypeId};

use crate::effects::EffectTable;
use crate::env::TypedUnit;
use crate::taint::{
    TaintConfig, analyze_unit_taint_full, check_typed_unit_taint, direct_external_source_taint,
    publish_taint_summaries_into_effects,
};
use crate::tensor::check_ast_tensor_shapes;
use crate::unit_check::{UnitCheckEnv, check_ast_unit_annotations};

pub use self::shapes::check_call_shapes;
pub use self::units_lower::check_unit_bodies;
pub use self::user_facets::{is_facet_type, register_user_facet_decl_type};

/// Facet families a parsed unit mentions anywhere in its AST.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct FacetUse {
    /// `units(...)` or `assumedUnits(...)` appears as a type facet, value facet,
    /// `without` clause, `::units` read, or declaration annotation, or a
    /// `.to(...)` method is called.
    pub units: bool,
    /// `taint(...)` or `secret` appears as a type facet, value facet, `without`
    /// clause, or declaration annotation.
    pub taint: bool,
    /// At least one sized array type `[T; d1, ..., dk]` appears.
    pub shapes: bool,
    /// `order(...)` appears as a facet, or `@nonblocking` as an annotation.
    pub order: bool,
    /// `inexact(...)` or `precision(...)` appears as a facet.
    pub precision: bool,
    /// `approx` appears as a facet or annotation.
    pub approx: bool,
    /// `layout(...)` appears as a facet.
    pub layout: bool,
    /// A `Fixed`, `UFixed`, or `Quant` type appears.
    pub quant: bool,
    /// A `complex`, `quat`, or `oct` type or constructor appears.
    pub algebras: bool,
}

/// Division-algebra type names (`design/04-04 §8.3`).
const ALGEBRA_TYPES: &[&str] = &[
    "complex",
    "Complex",
    "ComplexF64",
    "ComplexInt",
    "quat",
    "Quat",
    "QuatF64",
    "QuatInt",
    "oct",
    "Oct",
    "OctF64",
    "OctInt",
];

/// Records the family a facet or annotation name belongs to.
fn note_facet(name: Option<&str>, used: &mut FacetUse) {
    match name {
        Some("units" | "assumedUnits") => used.units = true,
        Some("taint" | "secret") => used.taint = true,
        Some("order" | "nonblocking" | "pure" | "cryptosafe" | "port" | "stateless") => {
            used.order = true;
        }
        Some("inexact" | "precision") => used.precision = true,
        Some("approx") => used.approx = true,
        Some("layout") => used.layout = true,
        _ => {}
    }
}

/// Records the family a type or value name belongs to.
fn note_name(name: Option<&str>, used: &mut FacetUse) {
    match name {
        Some("Fixed" | "UFixed" | "Quant") => used.quant = true,
        Some("quat4" | "oct8") => used.algebras = true,
        Some(
            "pmu_open" | "pmu_start" | "pmu_stop_read" | "pmu_close" | "heap_alloc_bytes"
            | "heap_live_objects",
        ) => used.order = true,
        Some(n) if ALGEBRA_TYPES.contains(&n) => used.algebras = true,
        _ => {}
    }
}

/// Scans every type, expression, and declaration node once (`O(|AST| log |facets|)`).
#[must_use]
pub fn scan_facet_use(ast: &AstArena, interner: &Interner) -> FacetUse {
    let mut used = FacetUse::default();
    let note = |sym: SymId, used: &mut FacetUse| note_facet(interner.resolve(sym), used);
    for i in 0..ast.type_count() {
        let tid = TypeId(i as u32);
        for f in ast.type_facets(tid).unwrap_or_default() {
            note(f.facet, &mut used);
        }
        used.shapes |= ast.array_type_dims(tid).is_some();
        if let Some(Type::Name(path) | Type::Apply { path, .. }) = ast.ty(tid) {
            note_name(path.last().and_then(|s| interner.resolve(*s)), &mut used);
        }
    }
    for i in 0..ast.expr_count() {
        match ast.expr(ExprId(i as u32)) {
            Some(
                Expr::WithFacet { facet, .. }
                | Expr::Without { facet, .. }
                | Expr::ReadFacet { facet, .. },
            ) => note(*facet, &mut used),
            Some(Expr::MethodCall { method, .. }) => {
                used.units |= interner.resolve(*method) == Some("to");
            }
            Some(Expr::Call { callee, .. }) => {
                if let Some(Expr::Name(sym)) = ast.expr(*callee) {
                    note_name(interner.resolve(*sym), &mut used);
                }
            }
            _ => {}
        }
    }
    for i in 0..ast.decl_count() {
        if let Some(Decl::Annotated { annots, .. }) = ast.decl(DeclId(i as u32)) {
            for a in annots {
                note(a.name, &mut used);
            }
        }
    }
    used
}

/// Runs the unit, tensor-shape, and taint checkers over a checked unit and
/// appends every diagnostic to `typed.diags`.
///
/// Unit bodies are only inferred when the unit's facet text is valid, so a bad
/// `UnitText` reports once instead of once per use.
pub fn check_typed_unit_facets(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    check_typed_unit_facets_with_taint(typed, ast, top_decls, resolved, interner, None);
}

/// Runs [`check_typed_unit_facets`] using an optional custom [`TaintConfig`]
/// lattice/sink configuration (`None` selects [`TaintConfig::standard`]).
pub fn check_typed_unit_facets_with_taint(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
    taint_cfg: Option<&TaintConfig>,
) {
    let (facets, diags) = user_facets::check_user_facets(ast, top_decls, interner);
    extend_new(typed, diags);
    if !facets.is_empty() {
        let (flow_diags, rewrites) =
            user_flow::check_user_facet_flow(ast, resolved, &typed.arena, interner, &facets);
        extend_new(typed, flow_diags);
        typed.unit_rewrites.extend(rewrites);
    }
    typed.user_facets = facets.into_keys().collect();
    typed.linalg_ad.linalg_atoms = Some((
        interner.intern("dimensionMismatch"),
        interner.intern("singularMatrix"),
    ));
    let used = scan_facet_use(ast, interner);
    let mut active_unit_env = None;
    if (used.units || used.shapes || used.algebras)
        && let Ok(mut env) = UnitCheckEnv::with_prelude(interner)
    {
        if used.units {
            let report = check_ast_unit_annotations(&mut env, ast, top_decls, interner);
            extend_new(typed, report.diagnostics);
            let diags = check_unit_bodies(&mut env, ast, top_decls, resolved, typed, interner);
            extend_new(typed, diags);
        }
        if used.shapes {
            let report = check_ast_tensor_shapes(&mut env, ast, top_decls, interner);
            extend_new(typed, report.diagnostics);
            check_call_shapes(ast, top_decls, resolved, interner, &mut typed.diags);
        }
        families::check_env_families(used, &mut env, typed, (ast, top_decls), interner);
        active_unit_env = Some(env);
    }
    families::check_typed_families(used, typed, (ast, top_decls), resolved, interner);
    crate::ad::wire_post::check_unit_ad_post_facets(
        typed,
        ast,
        top_decls,
        resolved,
        active_unit_env.as_mut(),
        interner,
    );
    // Run taint whenever any taint/secret/sanitizer/cryptosafe/foreign facet,
    // implicit external port read, or `compile(...)` call exists (`design/04-04 §6.1`).
    if used.taint
        || !typed.r7.rt_compile_sites.is_empty()
        || unit_may_carry_taint(ast, resolved, &typed.effects, interner)
    {
        let table = match taint_cfg {
            Some(cfg) => analyze_unit_taint_full(
                ast,
                top_decls,
                resolved,
                (
                    Some(&typed.selected_calls),
                    Some(&typed.indirect_call_arg_order),
                ),
                &typed.effects,
                interner,
                cfg,
            ),
            None => check_typed_unit_taint(ast, top_decls, resolved, typed, interner),
        };
        extend_new(typed, table.diags.as_slice().iter().cloned());
        publish_taint_summaries_into_effects(&table, &mut typed.effects, interner);
        crate::rt_compile_wire::check_unit_rt_compile_security(
            typed, ast, top_decls, resolved, &table, interner,
        );
    }
    crate::persist_store_wire::check_unit_persist_stores(typed, ast, top_decls, resolved, interner);
}

/// Exact `O(|AST|)` check returning `true` iff the unit contains any taint,
/// secret, sanitizer, `@cryptosafe`, `@foreign`, built-in port facet, or
/// implicit external port read (`direct_external_source_taint`).
fn unit_may_carry_taint(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    effects: &EffectTable,
    interner: &Interner,
) -> bool {
    let is_taint_sym = |sym: SymId| {
        matches!(
            interner.resolve(sym),
            Some(
                "taint"
                    | "secret"
                    | "sanitizer"
                    | "cryptosafe"
                    | "foreign"
                    | "inStream"
                    | "pull"
                    | "store"
            )
        )
    };
    let empty_ports = FastHashSet::default();
    for i in 0..ast.decl_count() {
        if let Some(Decl::Annotated { annots, .. }) = ast.decl(DeclId(i as u32))
            && annots.iter().any(|a| is_taint_sym(a.name))
        {
            return true;
        }
    }
    for i in 0..ast.expr_count() {
        let eid = ExprId(i as u32);
        if let Some(
            Expr::WithFacet { facet, .. }
            | Expr::Without { facet, .. }
            | Expr::ReadFacet { facet, .. },
        ) = ast.expr(eid)
            && is_taint_sym(*facet)
        {
            return true;
        }
        if !direct_external_source_taint(ast, resolved, effects, &empty_ports, eid, interner)
            .is_clean()
        {
            return true;
        }
    }
    false
}

fn diag_key(d: &DiagDoc) -> (DiagCode, Option<Span>) {
    (d.code, d.labels.iter().find(|l| l.primary).map(|l| l.span))
}

/// Appends `docs`, skipping each diagnostic whose code and primary span type
/// checking already reported (type lowering reports `E_TENSOR_INVALID_DIM`).
fn extend_new(typed: &mut TypedUnit, docs: impl IntoIterator<Item = DiagDoc>) {
    let seen: FastHashSet<_> = typed.diags.as_slice().iter().map(diag_key).collect();
    for d in docs {
        if !seen.contains(&diag_key(&d)) {
            typed.diags.push(d);
        }
    }
}
