//! Compile-time embedded standard Zed prelude (`zed/prelude/core.zed`,
//! `zed/prelude/math.zed`, `zed/prelude/codec.zed`), deterministic framed
//! BLAKE3 content hashing, and pure prelude export loading (`R2-04`
//! `prelude-load`, `R5-01b/codec-trait`).

use std::collections::{BTreeSet, VecDeque};

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId};
use zed_syntax::{ParseOutput, parse_module};

use crate::export_hash::compute_unit_export_address;
use crate::model::{DefKind, UnitId, Visibility};
use crate::prelude::PreludeConfig;
pub use crate::prelude::{EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES};
use crate::units::UnitGraph;
use crate::walk::WalkCtx;

/// Embedded source of `zed/prelude/core.zed`.
pub const EMBEDDED_PRELUDE_CORE_SOURCE: &str = include_str!("../../../zed/prelude/core.zed");
/// Embedded source of `zed/prelude/math.zed`.
pub const EMBEDDED_PRELUDE_MATH_SOURCE: &str = include_str!("../../../zed/prelude/math.zed");
/// Embedded source of `zed/prelude/codec.zed`.
pub const EMBEDDED_PRELUDE_CODEC_SOURCE: &str = include_str!("../../../zed/prelude/codec.zed");
/// Embedded source of `zed/prelude/codec_bin.zed`.
pub const EMBEDDED_PRELUDE_CODEC_BIN_SOURCE: &str =
    include_str!("../../../zed/prelude/codec_bin.zed");
/// Embedded source of `zed/prelude/codec_text.zed`.
pub const EMBEDDED_PRELUDE_CODEC_TEXT_SOURCE: &str =
    include_str!("../../../zed/prelude/codec_text.zed");
/// Embedded source of `zed/prelude/algebras.zed`.
pub const EMBEDDED_PRELUDE_ALGEBRAS_SOURCE: &str =
    include_str!("../../../zed/prelude/algebras.zed");
/// Embedded source of `zed/prelude/linalg.zed`.
pub const EMBEDDED_PRELUDE_LINALG_SOURCE: &str = include_str!("../../../zed/prelude/linalg.zed");
/// Embedded source of `zed/prelude/interval_set.zed`.
pub const EMBEDDED_PRELUDE_INTERVAL_SET_SOURCE: &str =
    include_str!("../../../zed/prelude/interval_set.zed");
/// Embedded source of `zed/prelude/text.zed`.
pub const EMBEDDED_PRELUDE_TEXT_SOURCE: &str = include_str!("../../../zed/prelude/text.zed");

/// One compile-time embedded prelude unit descriptor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmbeddedPreludeUnit {
    /// Path segments identifying the prelude unit (`["prelude", "core"]`).
    pub path: &'static [&'static str],
    /// Canonical dotted name (`"prelude.core"`).
    pub dotted: &'static str,
    /// Embedded UTF-8 Zed source text.
    pub source: &'static str,
}

macro_rules! embedded_unit {
    ($name:literal, $src:ident) => {
        EmbeddedPreludeUnit {
            path: &["prelude", $name],
            dotted: concat!("prelude.", $name),
            source: $src,
        }
    };
}

/// Ordered list of all compile-time embedded standard prelude units.
pub const EMBEDDED_PRELUDE_UNITS: &[EmbeddedPreludeUnit] = &[
    embedded_unit!("core", EMBEDDED_PRELUDE_CORE_SOURCE),
    embedded_unit!("math", EMBEDDED_PRELUDE_MATH_SOURCE),
    embedded_unit!("codec", EMBEDDED_PRELUDE_CODEC_SOURCE),
    embedded_unit!("codec_bin", EMBEDDED_PRELUDE_CODEC_BIN_SOURCE),
    embedded_unit!("codec_text", EMBEDDED_PRELUDE_CODEC_TEXT_SOURCE),
    embedded_unit!("algebras", EMBEDDED_PRELUDE_ALGEBRAS_SOURCE),
    embedded_unit!("linalg", EMBEDDED_PRELUDE_LINALG_SOURCE),
    embedded_unit!("interval_set", EMBEDDED_PRELUDE_INTERVAL_SET_SOURCE),
    embedded_unit!("text", EMBEDDED_PRELUDE_TEXT_SOURCE),
];

/// Parsed and content-addressed representation of a single prelude unit.
#[derive(Clone, Debug)]
pub struct PreludeUnitData {
    /// Path segments (`["prelude", "core"]`).
    pub path: Vec<String>,
    /// Canonical dotted name (`"prelude.core"`).
    pub dotted: String,
    /// Synthetic [`FileId`] assigned during parsing.
    pub file_id: FileId,
    /// Raw UTF-8 source text.
    pub source: String,
    /// Parsed AST and syntax diagnostics.
    pub parsed: ParseOutput,
    /// Alpha-normalized framed BLAKE3 export content address (`Domain::Module`).
    pub export_address: Digest,
    /// Sorted deduplicated public value/function/method symbols (excludes structs).
    pub public_values: Vec<SymId>,
    /// Sorted deduplicated public type/struct symbols.
    pub public_types: Vec<SymId>,
    /// Sorted deduplicated public struct symbols (subset of `public_types`).
    pub public_structs: Vec<SymId>,
    /// Sorted deduplicated `local` value/function symbols (never exposed externally).
    pub local_values: Vec<SymId>,
    /// Sorted deduplicated `local` type/struct symbols (never exposed externally).
    pub local_types: Vec<SymId>,
}

/// Pure, immutable loaded prelude bundle containing all parsed units and a
/// deterministic framed BLAKE3 content hash.
#[derive(Clone, Debug)]
pub struct LoadedPrelude {
    /// Loaded prelude units in canonical order.
    pub units: Vec<PreludeUnitData>,
    /// Framed BLAKE3 content hash of the full prelude bundle (`Domain::Module`).
    pub content_hash: Digest,
}

impl LoadedPrelude {
    /// Builds a [`PreludeConfig`] containing the compiler built-ins plus all
    /// public prelude-unit exports (bound at Tier 4 so user declarations shadow cleanly).
    #[must_use]
    pub fn to_prelude_config(&self, interner: &mut StringInterner) -> PreludeConfig {
        let mut cfg = PreludeConfig::standard(interner);
        for unit in &self.units {
            for &ty_sym in &unit.public_types {
                if unit.public_structs.binary_search(&ty_sym).is_ok() {
                    cfg.add_unit_struct(ty_sym);
                } else {
                    cfg.add_unit_type(ty_sym);
                }
            }
            for &val_sym in &unit.public_values {
                cfg.add_unit_value(val_sym);
            }
        }
        cfg.unit_types.sort_unstable();
        cfg.unit_types.dedup();
        cfg.unit_structs.sort_unstable();
        cfg.unit_structs.dedup();
        cfg.unit_values.sort_unstable();
        cfg.unit_values.dedup();
        cfg
    }

    /// Returns `true` when `sym` is a publicly exported value/function from this prelude.
    #[must_use]
    pub fn contains_public_value(&self, sym: SymId) -> bool {
        self.units
            .iter()
            .any(|u| u.public_values.binary_search(&sym).is_ok())
    }

    /// Returns `true` when `sym` is a publicly exported type/struct from this prelude.
    #[must_use]
    pub fn contains_public_type(&self, sym: SymId) -> bool {
        self.units
            .iter()
            .any(|u| u.public_types.binary_search(&sym).is_ok())
    }

    /// Returns `true` when `sym` is a publicly exported struct from this prelude.
    #[must_use]
    pub fn contains_public_struct(&self, sym: SymId) -> bool {
        self.units
            .iter()
            .any(|u| u.public_structs.binary_search(&sym).is_ok())
    }

    /// Returns the sorted, deduplicated public export names across all prelude units.
    #[must_use]
    pub fn exported_names(&self, interner: &StringInterner) -> Vec<String> {
        let mut names = Vec::new();
        for unit in &self.units {
            for &sym in unit.public_types.iter().chain(&unit.public_values) {
                names.push(interner.resolve_or_empty(sym).to_owned());
            }
        }
        names.sort();
        names.dedup();
        names
    }
}

/// Parses and content-addresses the compile-time embedded standard Zed prelude
/// (`zed/prelude/core.zed`, `zed/prelude/math.zed`) into `interner`.
#[must_use]
pub fn load_embedded_prelude(interner: &mut StringInterner, base_file_id: u32) -> LoadedPrelude {
    let specs: Vec<(&[&str], &str, &str)> = EMBEDDED_PRELUDE_UNITS
        .iter()
        .map(|u| (u.path, u.dotted, u.source))
        .collect();
    load_prelude_units(&specs, interner, base_file_id)
}

/// Parses and content-addresses an explicit list of `(path, dotted, source)`
/// prelude units into `interner`.
#[must_use]
pub fn load_prelude_units(
    specs: &[(&[&str], &str, &str)],
    interner: &mut StringInterner,
    base_file_id: u32,
) -> LoadedPrelude {
    let mut units = Vec::with_capacity(specs.len());
    let mut hash_entries: Vec<(&str, &str, Digest)> = Vec::with_capacity(specs.len());
    for (idx, &(path, dotted, source)) in specs.iter().enumerate() {
        let offset = u32::try_from(idx).unwrap_or(u32::MAX);
        let file_id = FileId(base_file_id.saturating_add(offset));
        let parsed = parse_module(file_id, source, interner);
        let export_address =
            compute_unit_export_address(&parsed.arena, &parsed.top_decls, interner);
        let names = collect_decl_names(&parsed.arena, &parsed.top_decls);
        hash_entries.push((dotted, source, export_address));
        units.push(PreludeUnitData {
            path: path.iter().map(|&s| s.to_owned()).collect(),
            dotted: dotted.to_owned(),
            file_id,
            source: source.to_owned(),
            parsed,
            export_address,
            public_values: names.pub_vals,
            public_types: names.pub_tys,
            public_structs: names.pub_structs,
            local_values: names.loc_vals,
            local_types: names.loc_tys,
        });
    }
    let content_hash = compute_prelude_bundle_hash(&hash_entries);
    LoadedPrelude {
        units,
        content_hash,
    }
}

/// Computes the deterministic framed BLAKE3 content hash of the compile-time
/// embedded standard Zed prelude (`Domain::Module`).
#[must_use]
pub fn compute_embedded_prelude_hash() -> Digest {
    let mut interner = StringInterner::new();
    load_embedded_prelude(&mut interner, 0).content_hash
}

/// Computes a framed BLAKE3 bundle digest (`Domain::Module`) over ordered
/// `(dotted_path, source_text, export_address)` prelude unit tuples.
#[must_use]
pub fn compute_prelude_bundle_hash(entries: &[(&str, &str, Digest)]) -> Digest {
    let mut hasher = Hasher::new(Domain::Module);
    hasher.write_str("zed-prelude-bundle-v1");
    hasher.write_u64(entries.len() as u64);
    for &(dotted, source, export_addr) in entries {
        hasher.write_str(dotted);
        hasher.write_str(source);
        hasher.write_digest(export_addr);
    }
    hasher.finish()
}

struct CollectedDeclNames {
    pub_vals: Vec<SymId>,
    pub_tys: Vec<SymId>,
    pub_structs: Vec<SymId>,
    loc_vals: Vec<SymId>,
    loc_tys: Vec<SymId>,
}

fn collect_decl_names(arena: &AstArena, top_decls: &[DeclId]) -> CollectedDeclNames {
    let mut out = CollectedDeclNames {
        pub_vals: Vec::new(),
        pub_tys: Vec::new(),
        pub_structs: Vec::new(),
        loc_vals: Vec::new(),
        loc_tys: Vec::new(),
    };
    for &raw in top_decls {
        let mut id = raw;
        while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
            id = *decl;
        }
        match arena.decl(id) {
            Some(
                Decl::Function { local, name, .. }
                | Decl::Method { local, name, .. }
                | Decl::Signature { local, name, .. },
            ) => (if *local {
                &mut out.loc_vals
            } else {
                &mut out.pub_vals
            })
            .push(*name),
            Some(Decl::Bind { local, targets, .. }) => {
                let dst = if *local {
                    &mut out.loc_vals
                } else {
                    &mut out.pub_vals
                };
                for target in targets {
                    if let BindTarget::Name(sym) = *target {
                        dst.push(sym);
                    }
                }
            }
            Some(Decl::Struct { local, name, .. }) => {
                if *local {
                    out.loc_tys.push(*name);
                } else {
                    out.pub_tys.push(*name);
                    out.pub_structs.push(*name);
                }
            }
            Some(Decl::TypeAlias { local, name, .. }) => {
                (if *local {
                    &mut out.loc_tys
                } else {
                    &mut out.pub_tys
                })
                .push(*name);
            }
            _ => {}
        }
    }
    for list in [
        &mut out.pub_vals,
        &mut out.pub_tys,
        &mut out.pub_structs,
        &mut out.loc_vals,
        &mut out.loc_tys,
    ] {
        list.sort_unstable();
        list.dedup();
    }
    out
}

pub(crate) enum UnitPreludeSource<'a> {
    Units(&'a [UnitId]),
    Config(&'a PreludeConfig),
    None,
}

pub(crate) fn collect_prelude_reach(
    graph: &UnitGraph,
    prelude_units: &[UnitId],
) -> BTreeSet<UnitId> {
    let mut reach = BTreeSet::new();
    let mut queue = VecDeque::new();
    for &uid in prelude_units {
        if reach.insert(uid) {
            queue.push_back(uid);
        }
    }
    while let Some(uid) = queue.pop_front() {
        let Some(info) = graph.unit(uid) else {
            continue;
        };
        for spec in &info.imports {
            if let Some(dep) = graph.lookup_path(&spec.path)
                && reach.insert(dep)
            {
                queue.push_back(dep);
            }
        }
    }
    reach
}

pub(crate) fn order_prelude_first(
    raw_order: &[UnitId],
    prelude_reach: &BTreeSet<UnitId>,
) -> Vec<UnitId> {
    if prelude_reach.is_empty() {
        return raw_order.to_vec();
    }
    let mut ordered = Vec::with_capacity(raw_order.len());
    for &uid in raw_order {
        if prelude_reach.contains(&uid) {
            ordered.push(uid);
        }
    }
    for &uid in raw_order {
        if !prelude_reach.contains(&uid) {
            ordered.push(uid);
        }
    }
    ordered
}

pub(crate) fn bind_unit_prelude_tier(ctx: &mut WalkCtx<'_>, source: UnitPreludeSource<'_>) {
    match source {
        UnitPreludeSource::None => {}
        UnitPreludeSource::Config(cfg) => bind_config_unit_prelude(ctx, cfg),
        UnitPreludeSource::Units(prelude_units) => bind_explicit_prelude_units(ctx, prelude_units),
    }
}

fn bind_config_unit_prelude(ctx: &mut WalkCtx<'_>, cfg: &PreludeConfig) {
    for &ty_sym in &cfg.unit_types {
        if !ctx.env.is_type_bound_in_current_scope(ty_sym) {
            let _ = ctx.env.define_type(
                ty_sym,
                DefKind::Prelude { is_func: false },
                Visibility::Public,
                Span::synthetic(),
                true,
            );
        }
    }
    for &st_sym in &cfg.unit_structs {
        if !ctx.env.is_type_bound_in_current_scope(st_sym)
            && let Ok(def_id) = ctx.env.define_type(
                st_sym,
                DefKind::Prelude { is_func: false },
                Visibility::Public,
                Span::synthetic(),
                true,
            )
        {
            ctx.prelude_struct_defs.insert(def_id);
        }
    }
    for &val_sym in &cfg.unit_values {
        if !ctx.env.is_bound_in_current_scope(val_sym)
            && !ctx.env.is_unit_bound_in_current_scope(val_sym)
        {
            let _ = ctx.env.define_value(
                val_sym,
                DefKind::Prelude { is_func: true },
                Visibility::Public,
                Span::synthetic(),
                true,
                true,
            );
        }
    }
}

fn bind_explicit_prelude_units(ctx: &mut WalkCtx<'_>, prelude_units: &[UnitId]) {
    let mut blocked_vals = zed_hash::FastHashSet::default();
    let mut blocked_types = zed_hash::FastHashSet::default();
    for &pid in prelude_units {
        let Some(info) = ctx.units.unit(pid) else {
            continue;
        };
        for (name, _) in info.exports.public_values() {
            if ctx.env.is_bound_in_current_scope(name)
                || ctx.env.is_unit_bound_in_current_scope(name)
            {
                blocked_vals.insert(name);
            }
        }
        for (ty_name, _) in info.exports.public_types() {
            if ctx.env.is_type_bound_in_current_scope(ty_name) {
                blocked_types.insert(ty_name);
            }
        }
    }
    for &pid in prelude_units {
        let Some(info) = ctx.units.unit(pid) else {
            continue;
        };
        for (name, defs) in info.exports.public_values() {
            if blocked_vals.contains(&name) {
                continue;
            }
            for &orig_def in defs {
                let overloadable = info.exports.is_exported_overloadable(orig_def);
                if ctx
                    .env
                    .bind_existing_value(name, orig_def, Span::synthetic(), overloadable)
                    .is_ok()
                {
                    let sc = ctx.env.current_scope();
                    ctx.env.sg_log.record_wildcard(
                        sc,
                        crate::model::Namespace::Value,
                        name,
                        orig_def,
                    );
                    if info.exports.is_exported_method(orig_def) {
                        ctx.env.register_method(name, orig_def);
                    }
                }
            }
        }
        for (ty_name, ty_def) in info.exports.public_types() {
            if !blocked_types.contains(&ty_name) && !ctx.env.is_type_bound_in_current_scope(ty_name)
            {
                let _ = ctx
                    .env
                    .bind_existing_type(ty_name, ty_def, Span::synthetic());
                let sc = ctx.env.current_scope();
                ctx.env
                    .sg_log
                    .record_wildcard(sc, crate::model::Namespace::Type, ty_name, ty_def);
            }
        }
    }
}
