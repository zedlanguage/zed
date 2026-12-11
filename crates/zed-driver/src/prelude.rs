//! Pure, zero-global-state embedded prelude loader, precompiled
//! [`PreludeInterface`] demand-driven transitive dependency extractor, and
//! mode-aware hygienic source linker (`R2-04` `prelude-load`).
//!
//! Appends only the transitively referenced declarations from `zed/prelude/*.zed`
//! AFTER user source text so user byte spans, line numbers, and DWARF5 tables
//! never shift, while hygienically mangling `local` prelude helpers, gating
//! field UFCS strictly to unary callables (skipping `Expr::SafeField`), and
//! converting block-level `local` bindings cleanly for [`SyntaxMode::DotAssign`].

use std::borrow::Cow;
use std::collections::BTreeSet;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_resolve::{
    DefKind, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, EMBEDDED_PRELUDE_UNITS,
    PreludeConfig, PreludeInterface, Resolution, ResolvedUnit, compute_embedded_prelude_hash,
    embedded_prelude_unit_mask, is_embedded_prelude_export, is_embedded_prelude_unary_func,
    resolve_unit,
};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, Type, TypeId};
use zed_syntax::{SyntaxMode, parse_module_with_mode};

use crate::DriverError;
use crate::pipeline::{CompileConfig, CompiledUnit, compile_prepared_source};
use crate::prelude_scan::{collect_user_top_names, emit_transitive_from_interface};
pub use crate::prelude_scan::{
    might_reference_embedded_prelude, might_reference_prelude_interface,
};

/// Hygienic identifier prefix reserved for mangled internal or shadowed prelude items.
pub const PRELUDE_MANGLE_PREFIX: &str = "__zed_prel_";

/// Result of preparing a Zed source string with the embedded standard prelude.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreparedPreludeSource<'a> {
    /// Effective source passed to downstream compilation (borrowed unchanged on fast path).
    pub source: Cow<'a, str>,
    /// `true` when at least one embedded prelude declaration was linked.
    pub prelude_used: bool,
    /// Number of embedded prelude declarations appended.
    pub included_decls: usize,
    /// Byte offset where compiler-linked embedded prelude declarations begin (`None` if unused).
    pub trusted_prelude_start: Option<u32>,
}

impl<'a> PreparedPreludeSource<'a> {
    const fn unchanged(source: &'a str) -> Self {
        Self {
            source: Cow::Borrowed(source),
            prelude_used: false,
            included_decls: 0,
            trusted_prelude_start: None,
        }
    }
}

/// Returns the deterministic framed BLAKE3 content hash (`Domain::Module`) of
/// the compile-time embedded standard Zed prelude.
#[must_use]
pub fn embedded_prelude_hash() -> Digest {
    compute_embedded_prelude_hash()
}

/// Returns the sorted canonical public export names exposed by the embedded
/// standard Zed prelude (`zed/prelude/*.zed`).
#[must_use]
pub const fn embedded_prelude_exports() -> &'static [&'static str] {
    EMBEDDED_PRELUDE_EXPORT_NAMES
}

pub(crate) struct ForcedMangled {
    pub(crate) vals: BTreeSet<String>,
    pub(crate) types: BTreeSet<String>,
}

struct ExportPreds<'a> {
    interface: Option<&'a PreludeInterface>,
}

impl ExportPreds<'_> {
    fn is_export(&self, name: &str) -> bool {
        match self.interface {
            Some(iface) => iface.contains_public_export(name),
            None => is_embedded_prelude_export(name),
        }
    }

    fn is_struct(&self, name: &str) -> bool {
        match self.interface {
            Some(iface) => iface.contains_public_struct(name),
            None => EMBEDDED_PRELUDE_STRUCT_NAMES.binary_search(&name).is_ok(),
        }
    }

    fn is_unary_func(&self, name: &str) -> bool {
        match self.interface {
            Some(iface) => iface.is_unary_public_func(name),
            None => is_embedded_prelude_unary_func(name),
        }
    }
}

/// Demand-driven hygienic prelude preparation for a Zed source string in
/// [`SyntaxMode::DotAssign`].
#[must_use]
pub fn prepare_source_with_prelude<'a>(
    source: &'a str,
    use_prelude: bool,
) -> PreparedPreludeSource<'a> {
    prepare_source_with_mode(source, use_prelude, SyntaxMode::DotAssign)
}

/// Demand-driven hygienic prelude preparation for a Zed source string under an
/// explicit [`SyntaxMode`] (`Legacy` or `DotAssign`), avoiding prelude parsing
/// altogether when no prelude export is referenced and loading only the minimal
/// unit closure otherwise.
#[must_use]
pub fn prepare_source_with_mode<'a>(
    source: &'a str,
    use_prelude: bool,
    mode: SyntaxMode,
) -> PreparedPreludeSource<'a> {
    if !use_prelude || !might_reference_embedded_prelude(source) {
        return PreparedPreludeSource::unchanged(source);
    }

    let mut interner = Interner::new();
    let user_parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let cfg = PreludeConfig::embedded_standard(&mut interner);
    let user_res = resolve_unit(&user_parsed.arena, &user_parsed.top_decls, &interner, &cfg);
    let preds = ExportPreds { interface: None };

    let (user_top_vals, user_top_types) =
        collect_user_top_names(&user_parsed.arena, &user_parsed.top_decls, &interner);
    let (mut needed_public, forced) = collect_referenced_prelude_names(
        &user_parsed.arena,
        &user_res,
        &interner,
        &preds,
        &user_top_vals,
        &user_top_types,
    );
    expand_ad_math_companions(source, &preds, &mut needed_public);
    if needed_public.is_empty() {
        return PreparedPreludeSource::unchanged(source);
    }

    let mask = embedded_prelude_unit_mask(needed_public.iter().map(String::as_str));
    let mut specs: Vec<(&[&str], &str, &str)> = Vec::new();
    let mut unit_sources: Vec<&str> = Vec::new();
    for (idx, unit) in EMBEDDED_PRELUDE_UNITS.iter().enumerate() {
        if (mask & (1u16 << idx)) != 0 {
            specs.push((unit.path, unit.dotted, unit.source));
            unit_sources.push(unit.source);
        }
    }
    let subset_iface = PreludeInterface::from_units(&specs, 1);
    finish_prepared_source(
        source,
        &subset_iface,
        &unit_sources,
        &needed_public,
        &forced,
        &user_top_vals,
        &user_top_types,
        mode,
    )
}

const EMBEDDED_PRELUDE_SOURCES: [&str; 9] = [
    EMBEDDED_PRELUDE_UNITS[0].source,
    EMBEDDED_PRELUDE_UNITS[1].source,
    EMBEDDED_PRELUDE_UNITS[2].source,
    EMBEDDED_PRELUDE_UNITS[3].source,
    EMBEDDED_PRELUDE_UNITS[4].source,
    EMBEDDED_PRELUDE_UNITS[5].source,
    EMBEDDED_PRELUDE_UNITS[6].source,
    EMBEDDED_PRELUDE_UNITS[7].source,
    EMBEDDED_PRELUDE_UNITS[8].source,
];

/// Demand-driven hygienic prelude preparation backed by a precompiled embedded
/// [`PreludeInterface`], performing zero `.zed` prelude re-parsing on every call
/// and zero heap allocation on clean files.
#[must_use]
pub fn prepare_source_with_interface<'a>(
    source: &'a str,
    use_prelude: bool,
    mode: SyntaxMode,
    interface: &PreludeInterface,
) -> PreparedPreludeSource<'a> {
    prepare_source_with_custom_interface(
        source,
        use_prelude,
        mode,
        interface,
        &EMBEDDED_PRELUDE_SOURCES,
    )
}

/// Demand-driven hygienic prelude preparation backed by an explicit precompiled
/// [`PreludeInterface`] and matching `unit_sources` slice (aligned 1-to-1 with
/// `interface.units()`), performing zero `.zed` prelude re-parsing.
#[must_use]
pub fn prepare_source_with_custom_interface<'a>(
    source: &'a str,
    use_prelude: bool,
    mode: SyntaxMode,
    interface: &PreludeInterface,
    unit_sources: &[&str],
) -> PreparedPreludeSource<'a> {
    if !use_prelude || !might_reference_prelude_interface(source, interface) {
        return PreparedPreludeSource::unchanged(source);
    }

    let mut interner = Interner::new();
    let user_parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let cfg = interface.to_prelude_config(&mut interner);
    let user_res = resolve_unit(&user_parsed.arena, &user_parsed.top_decls, &interner, &cfg);
    let preds = ExportPreds {
        interface: Some(interface),
    };

    let (user_top_vals, user_top_types) =
        collect_user_top_names(&user_parsed.arena, &user_parsed.top_decls, &interner);
    let (mut needed_public, forced) = collect_referenced_prelude_names(
        &user_parsed.arena,
        &user_res,
        &interner,
        &preds,
        &user_top_vals,
        &user_top_types,
    );
    expand_ad_math_companions(source, &preds, &mut needed_public);
    if needed_public.is_empty() {
        return PreparedPreludeSource::unchanged(source);
    }

    finish_prepared_source(
        source,
        interface,
        unit_sources,
        &needed_public,
        &forced,
        &user_top_vals,
        &user_top_types,
        mode,
    )
}

/// Compiles `source` under `mode` using a precompiled embedded [`PreludeInterface`]
/// so repeated compilations skip prelude parsing completely.
pub fn compile_source_with_prelude_interface(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    mode: SyntaxMode,
    interface: &PreludeInterface,
) -> Result<CompiledUnit, DriverError> {
    let prepared = prepare_source_with_interface(source, config.use_prelude, mode, interface);
    compile_prepared_source(file_name, prepared, config, mode, None)
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits and appends transitive prelude declarations using pre-collected user/forced name sets"
)]
fn finish_prepared_source<'a>(
    source: &'a str,
    interface: &PreludeInterface,
    unit_sources: &[&str],
    needed_public: &BTreeSet<String>,
    forced: &ForcedMangled,
    user_top_vals: &BTreeSet<String>,
    user_top_types: &BTreeSet<String>,
    mode: SyntaxMode,
) -> PreparedPreludeSource<'a> {
    let (emitted, included_decls) = emit_transitive_from_interface(
        interface,
        unit_sources,
        needed_public,
        forced,
        user_top_vals,
        user_top_types,
        mode,
    );
    let mut combined =
        String::with_capacity(source.len().saturating_add(emitted.len()).saturating_add(3));
    combined.push_str(source);
    if !source.ends_with('\n') {
        combined.push('\n');
    }
    combined.push('\n');
    combined.push_str(&emitted);
    PreparedPreludeSource {
        source: Cow::Owned(combined),
        prelude_used: true,
        included_decls,
        trusted_prelude_start: Some(u32::try_from(source.len()).unwrap_or(u32::MAX)),
    }
}

fn expand_ad_math_companions(source: &str, preds: &ExportPreds<'_>, needed: &mut BTreeSet<String>) {
    let mentions_ad = [
        "jvp(",
        "vjp(",
        "grad(",
        "gradient(",
        "hvp(",
        "diff(",
        "derivative(",
    ]
    .iter()
    .any(|kw| source.contains(kw));
    if !mentions_ad {
        return;
    }
    let pairs = [
        ("sin", "cos"),
        ("cos", "sin"),
        ("tan", "cos"),
        ("tan", "sin"),
    ];
    for (src_name, companion) in pairs {
        if needed.contains(src_name) && preds.is_export(companion) {
            needed.insert(companion.to_owned());
        }
    }
}
fn collect_referenced_prelude_names(
    arena: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    preds: &ExportPreds<'_>,
    user_vals: &BTreeSet<String>,
    user_types: &BTreeSet<String>,
) -> (BTreeSet<String>, ForcedMangled) {
    let mut needed = BTreeSet::new();
    let mut forced = ForcedMangled {
        vals: BTreeSet::new(),
        types: BTreeSet::new(),
    };

    for (expr_id, res) in resolved.expr_resolutions() {
        match arena.expr(expr_id) {
            // `s?.field` is strictly a safe field projection and never invokes UFCS.
            Some(Expr::SafeField { .. }) => continue,
            // `s.field` may only invoke unary-arity prelude UFCS (`recv.fn`),
            // preventing struct fields like `s.complex` from injecting `ComplexInt`.
            Some(Expr::Field { .. }) => {
                record_resolution_prelude_refs(res, resolved, interner, preds, true, &mut needed);
            }
            _ => {
                record_resolution_prelude_refs(res, resolved, interner, preds, false, &mut needed);
            }
        }
    }
    for (_, res) in resolved.type_resolutions() {
        record_resolution_prelude_refs(res, resolved, interner, preds, false, &mut needed);
    }
    for (_, res) in resolved.pat_resolutions() {
        record_resolution_prelude_refs(res, resolved, interner, preds, false, &mut needed);
    }
    scan_forced_mangled_refs(
        arena,
        interner,
        preds,
        user_vals,
        user_types,
        &mut needed,
        &mut forced,
    );
    (needed, forced)
}

fn record_resolution_prelude_refs(
    res: &Resolution,
    resolved: &ResolvedUnit,
    interner: &Interner,
    preds: &ExportPreds<'_>,
    unary_ufcs_only: bool,
    needed: &mut BTreeSet<String>,
) {
    match res {
        Resolution::Single(def_id) => {
            maybe_record_prelude_def(*def_id, resolved, interner, preds, unary_ufcs_only, needed);
        }
        Resolution::Overload(set_id)
        | Resolution::Ufcs {
            candidates: set_id, ..
        } => {
            if let Some(set) = resolved.overload_set(*set_id) {
                for &def_id in &set.candidates {
                    maybe_record_prelude_def(
                        def_id,
                        resolved,
                        interner,
                        preds,
                        unary_ufcs_only,
                        needed,
                    );
                }
            }
        }
        Resolution::UnitQual(_) | Resolution::Error => {}
    }
}

fn maybe_record_prelude_def(
    def_id: zed_resolve::DefId,
    resolved: &ResolvedUnit,
    interner: &Interner,
    preds: &ExportPreds<'_>,
    unary_ufcs_only: bool,
    needed: &mut BTreeSet<String>,
) {
    let Some(info) = resolved.def(def_id) else {
        return;
    };
    if !matches!(info.kind, DefKind::Prelude { .. }) {
        return;
    }
    let name = interner.resolve_or_empty(info.name);
    let allowed = if unary_ufcs_only {
        preds.is_unary_func(name)
    } else {
        preds.is_export(name)
    };
    if allowed {
        needed.insert(name.to_owned());
    }
}

fn scan_forced_mangled_refs(
    arena: &AstArena,
    interner: &Interner,
    preds: &ExportPreds<'_>,
    user_vals: &BTreeSet<String>,
    user_types: &BTreeSet<String>,
    needed: &mut BTreeSet<String>,
    forced: &mut ForcedMangled,
) {
    let mut record = |sym: SymId, is_type: bool, unary_only: bool| {
        let name = interner.resolve_or_empty(sym);
        if (is_type && user_types.contains(name)) || (!is_type && user_vals.contains(name)) {
            return;
        }
        let Some(orig) = name.strip_prefix(PRELUDE_MANGLE_PREFIX) else {
            return;
        };
        let valid = if unary_only {
            preds.is_unary_func(orig)
        } else {
            preds.is_export(orig)
        };
        if valid {
            needed.insert(orig.to_owned());
            if is_type || preds.is_struct(orig) {
                forced.types.insert(orig.to_owned());
            }
            if !is_type {
                forced.vals.insert(orig.to_owned());
            }
        }
    };
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        match arena.expr(ExprId(raw)) {
            Some(
                Expr::Name(sym)
                | Expr::MethodCall { method: sym, .. }
                | Expr::InfixCall { op: sym, .. },
            ) => record(*sym, false, false),
            Some(Expr::Field { field: sym, .. }) => record(*sym, false, true),
            _ => {}
        }
    }
    for raw in 0..u32::try_from(arena.type_count()).unwrap_or(u32::MAX) {
        if let Some(Type::Name(path) | Type::Apply { path, .. }) = arena.ty(TypeId(raw))
            && let [sym] = path.as_slice()
        {
            record(*sym, true, false);
        }
    }
    for raw in 0..u32::try_from(arena.pat_count()).unwrap_or(u32::MAX) {
        if let Some(Pat::Ctor { path, .. }) = arena.pat(PatId(raw))
            && let [sym] = path.as_slice()
        {
            record(*sym, true, false);
        }
    }
}
