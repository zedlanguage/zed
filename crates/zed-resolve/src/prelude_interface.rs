//! Deterministic, zero-global-state precompiled prelude interface with framed
//! binary BLAKE3-256 serialization and `O(1)` export lookup (`R2-04` `prelude-load`).
//!
//! Eliminates repeated re-parsing of embedded `zed/prelude/*.zed` files by
//! compiling unit export tables, unary-UFCS arity flags, declaration byte spans,
//! and transitive declaration dependency edges into a pure, immutable
//! [`PreludeInterface`] value validated by framed BLAKE3 content digests.

use std::collections::VecDeque;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::StringInterner;

use crate::prelude::PreludeConfig;
pub use crate::prelude_interface_codec::{
    PRELUDE_INTERFACE_INTEGRITY_DOMAIN, compute_interface_integrity_digest,
};
use crate::prelude_interface_codec::{decode_interface, encode_interface};
pub use crate::prelude_interface_verify::PreludeInterfaceError;
use crate::prelude_interface_verify::{
    decl_identities, populate_decl_deps, resolve_sorted_names, verify_against_embedded_units,
    verify_against_unit_sources,
};
use crate::prelude_load::{LoadedPrelude, load_embedded_prelude, load_prelude_units};
use crate::prelude_tables::is_decl_unary_callable;

/// 8-byte file magic prefixing serialized [`PreludeInterface`] blobs.
pub const PRELUDE_INTERFACE_MAGIC: &[u8; 8] = b"ZEDPREL1";

/// Current binary format version for [`PreludeInterface`].
pub const PRELUDE_INTERFACE_VERSION: u32 = 1;

const FLAG_PUB_VALUE: u8 = 1 << 0;
const FLAG_PUB_TYPE: u8 = 1 << 1;
const FLAG_PUB_STRUCT: u8 = 1 << 2;
const FLAG_UNARY_FUNC: u8 = 1 << 3;

/// Namespace kind of a precompiled top-level prelude declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PreludeDeclKind {
    /// Value, function, method, or signature declaration.
    Value,
    /// Type alias or tagged union declaration (`type Name = ...;`).
    TypeAlias,
    /// Struct declaration (`struct Name { ... }`).
    Struct,
}

impl PreludeDeclKind {
    /// Encodes the kind as a canonical single-byte binary discriminant.
    #[must_use]
    pub const fn to_tag(self) -> u8 {
        match self {
            Self::Value => 0,
            Self::TypeAlias => 1,
            Self::Struct => 2,
        }
    }

    /// Decodes a canonical binary discriminant back into [`PreludeDeclKind`].
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            0 => Some(Self::Value),
            1 => Some(Self::TypeAlias),
            2 => Some(Self::Struct),
            _ => None,
        }
    }
}

/// Precompiled descriptor for a single top-level declaration in a prelude unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreludeDeclInterface {
    /// Zero-based index into [`PreludeInterface::units`].
    pub unit_idx: u16,
    /// Declared identifier name.
    pub name: String,
    /// Namespace category of the declaration.
    pub kind: PreludeDeclKind,
    /// `true` when marked `local` in its defining prelude unit.
    pub is_local: bool,
    /// `true` when invocable via zero-argument field UFCS (`recv.name`).
    pub is_unary: bool,
    /// Inclusive UTF-8 byte start offset in the defining unit's source text.
    pub span_start: u32,
    /// Exclusive UTF-8 byte end offset in the defining unit's source text.
    pub span_end: u32,
    /// Sorted deduplicated indices into [`PreludeInterface::decls`] referenced by this decl.
    pub deps: Vec<u32>,
}

/// Precompiled summary for one prelude compilation unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreludeUnitInterface {
    /// Path segments identifying the unit (`["prelude", "core"]`).
    pub path: Vec<String>,
    /// Canonical dot-joined unit path (`"prelude.core"`).
    pub dotted: String,
    /// Framed BLAKE3-256 digest of the unit's raw UTF-8 source (`Domain::Source`).
    pub source_hash: Digest,
    /// Alpha-normalized framed BLAKE3 export content address (`Domain::Module`).
    pub export_address: Digest,
    /// Sorted deduplicated public value/function/method names.
    pub public_values: Vec<String>,
    /// Sorted deduplicated public type and struct names.
    pub public_types: Vec<String>,
    /// Sorted deduplicated public struct names (subset of `public_types`).
    pub public_structs: Vec<String>,
    /// Sorted deduplicated unary-callable public function/method names.
    pub unary_funcs: Vec<String>,
    /// Sorted deduplicated `local` value/function names.
    pub local_values: Vec<String>,
    /// Sorted deduplicated `local` type/struct names.
    pub local_types: Vec<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ExportMeta {
    flags: u8,
    decl_start: u32,
    decl_len: u32,
}

/// Pure, immutable, precompiled prelude interface supporting `O(1)` zero-alloc
/// symbol queries, `O(V + E)` transitive declaration extraction, and
/// deterministic BLAKE3-verified binary persistence.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PreludeInterface {
    format_version: u32,
    content_hash: Digest,
    units: Vec<PreludeUnitInterface>,
    decls: Vec<PreludeDeclInterface>,
    decl_id_pool: Vec<u32>,
    // Lookup-only O(1) index; never iterated in order-sensitive code.
    lookup: FastHashMap<String, ExportMeta>,
}

impl PreludeInterface {
    /// Compiles an immutable [`PreludeInterface`] from a parsed [`LoadedPrelude`].
    #[must_use]
    pub fn from_loaded(loaded: &LoadedPrelude, interner: &StringInterner) -> Self {
        let mut units = Vec::with_capacity(loaded.units.len());
        let mut decls = Vec::new();
        for (u_idx, unit) in loaded.units.iter().enumerate() {
            let unit_idx = u16::try_from(u_idx).unwrap_or(u16::MAX);
            let mut unary_funcs = Vec::new();
            for &raw_id in &unit.parsed.top_decls {
                let is_unary = is_decl_unary_callable(&unit.parsed.arena, raw_id);
                let Some(span) = unit.parsed.arena.decl_span(raw_id) else {
                    continue;
                };
                for (sym, kind, is_local) in decl_identities(&unit.parsed.arena, raw_id) {
                    let name = interner.resolve_or_empty(sym).to_owned();
                    if !is_local && is_unary {
                        unary_funcs.push(name.clone());
                    }
                    decls.push(PreludeDeclInterface {
                        unit_idx,
                        name,
                        kind,
                        is_local,
                        is_unary,
                        span_start: span.start.0,
                        span_end: span.end.0,
                        deps: Vec::new(),
                    });
                }
            }
            unary_funcs.sort();
            unary_funcs.dedup();
            units.push(PreludeUnitInterface {
                path: unit.path.clone(),
                dotted: unit.dotted.clone(),
                source_hash: Hasher::hash_str(Domain::Source, &unit.source),
                export_address: unit.export_address,
                public_values: resolve_sorted_names(&unit.public_values, interner),
                public_types: resolve_sorted_names(&unit.public_types, interner),
                public_structs: resolve_sorted_names(&unit.public_structs, interner),
                unary_funcs,
                local_values: resolve_sorted_names(&unit.local_values, interner),
                local_types: resolve_sorted_names(&unit.local_types, interner),
            });
        }
        populate_decl_deps(loaded, &mut decls);
        Self::assemble(PRELUDE_INTERFACE_VERSION, loaded.content_hash, units, decls)
    }

    /// Parses and compiles an explicit slice of `(path, dotted, source)` prelude
    /// units into a [`PreludeInterface`].
    #[must_use]
    pub fn from_units(specs: &[(&[&str], &str, &str)], base_file_id: u32) -> Self {
        let mut interner = StringInterner::new();
        let loaded = load_prelude_units(specs, &mut interner, base_file_id);
        Self::from_loaded(&loaded, &interner)
    }

    pub(crate) fn assemble(
        format_version: u32,
        content_hash: Digest,
        units: Vec<PreludeUnitInterface>,
        decls: Vec<PreludeDeclInterface>,
    ) -> Self {
        let mut by_name: FastHashMap<&str, Vec<u32>> =
            FastHashMap::with_capacity_and_hasher(decls.len(), Default::default());
        for (idx, decl) in decls.iter().enumerate() {
            if let Ok(id) = u32::try_from(idx) {
                by_name.entry(decl.name.as_str()).or_default().push(id);
            }
        }
        let mut decl_id_pool = Vec::with_capacity(decls.len());
        let mut lookup: FastHashMap<String, ExportMeta> = FastHashMap::default();
        lookup.reserve(by_name.len().saturating_add(16));
        for (name, ids) in by_name {
            let start = u32::try_from(decl_id_pool.len()).unwrap_or(u32::MAX);
            let len = u32::try_from(ids.len()).unwrap_or(u32::MAX);
            decl_id_pool.extend(ids);
            lookup.insert(
                name.to_owned(),
                ExportMeta {
                    flags: 0,
                    decl_start: start,
                    decl_len: len,
                },
            );
        }
        for unit in &units {
            mark_flags(&mut lookup, &unit.public_values, FLAG_PUB_VALUE);
            mark_flags(&mut lookup, &unit.public_types, FLAG_PUB_TYPE);
            mark_flags(&mut lookup, &unit.public_structs, FLAG_PUB_STRUCT);
            mark_flags(&mut lookup, &unit.unary_funcs, FLAG_UNARY_FUNC);
        }
        Self {
            format_version,
            content_hash,
            units,
            decls,
            decl_id_pool,
            lookup,
        }
    }

    /// Serializes this interface into a deterministic framed binary byte vector
    /// protected by a trailing BLAKE3-256 (`Domain::Module`) digest.
    #[must_use]
    pub fn encode_binary(&self) -> Vec<u8> {
        encode_interface(self)
    }

    /// Decodes a framed binary [`PreludeInterface`], failing closed on any
    /// corruption, tampering, version mismatch, or structural invariant violation.
    pub fn decode_binary(bytes: &[u8]) -> Result<Self, PreludeInterfaceError> {
        decode_interface(bytes)
    }

    /// Verifies this interface against the compile-time embedded standard prelude
    /// (`EMBEDDED_PRELUDE_UNITS`) without re-parsing any `.zed` AST.
    pub fn verify_against_embedded(&self) -> Result<(), PreludeInterfaceError> {
        verify_against_embedded_units(self)
    }

    /// Verifies this interface against explicit `(path, dotted, source)` prelude
    /// unit tuples without re-parsing any AST.
    pub fn verify_against_sources(
        &self,
        specs: &[(&[&str], &str, &str)],
    ) -> Result<(), PreludeInterfaceError> {
        verify_against_unit_sources(self, specs)
    }

    /// Returns the binary format version of this interface.
    #[must_use]
    pub const fn format_version(&self) -> u32 {
        self.format_version
    }

    /// Returns the framed BLAKE3 bundle digest (`Domain::Module`) in `O(1)`.
    #[must_use]
    pub const fn content_hash(&self) -> Digest {
        self.content_hash
    }

    /// Returns all unit interfaces in canonical order.
    #[must_use]
    pub fn units(&self) -> &[PreludeUnitInterface] {
        &self.units
    }

    /// Returns all top-level declaration interfaces in canonical order.
    #[must_use]
    pub fn decls(&self) -> &[PreludeDeclInterface] {
        &self.decls
    }

    /// Borrows a unit interface by zero-based index in `O(1)`.
    #[must_use]
    pub fn unit(&self, idx: u16) -> Option<&PreludeUnitInterface> {
        self.units.get(usize::from(idx))
    }

    /// Borrows a declaration interface by zero-based index in `O(1)`.
    #[must_use]
    pub fn decl(&self, idx: u32) -> Option<&PreludeDeclInterface> {
        self.decls.get(idx as usize)
    }

    /// Returns `true` when `name` is a public value/function export (`O(1)`, zero alloc).
    #[must_use]
    pub fn contains_public_value(&self, name: &str) -> bool {
        self.lookup
            .get(name)
            .is_some_and(|m| (m.flags & FLAG_PUB_VALUE) != 0)
    }

    /// Returns `true` when `name` is a public type or struct export (`O(1)`, zero alloc).
    #[must_use]
    pub fn contains_public_type(&self, name: &str) -> bool {
        self.lookup
            .get(name)
            .is_some_and(|m| (m.flags & FLAG_PUB_TYPE) != 0)
    }

    /// Returns `true` when `name` is a public struct export (`O(1)`, zero alloc).
    #[must_use]
    pub fn contains_public_struct(&self, name: &str) -> bool {
        self.lookup
            .get(name)
            .is_some_and(|m| (m.flags & FLAG_PUB_STRUCT) != 0)
    }

    /// Returns `true` when `name` is any public value, type, or struct export (`O(1)`, zero alloc).
    #[must_use]
    pub fn contains_public_export(&self, name: &str) -> bool {
        self.lookup
            .get(name)
            .is_some_and(|m| (m.flags & (FLAG_PUB_VALUE | FLAG_PUB_TYPE)) != 0)
    }

    /// Returns `true` when `name` is a unary-callable public function (`O(1)`, zero alloc).
    #[must_use]
    pub fn is_unary_public_func(&self, name: &str) -> bool {
        self.lookup
            .get(name)
            .is_some_and(|m| (m.flags & FLAG_UNARY_FUNC) != 0)
    }

    /// Returns all declaration indices bound to `name` in `O(1)` with zero allocation.
    #[must_use]
    pub fn lookup_decls(&self, name: &str) -> &[u32] {
        let Some(meta) = self.lookup.get(name) else {
            return &[];
        };
        let start = meta.decl_start as usize;
        let end = start.saturating_add(meta.decl_len as usize);
        self.decl_id_pool.get(start..end).unwrap_or(&[])
    }

    /// Builds a [`PreludeConfig`] containing compiler built-ins plus every public
    /// export recorded in this interface without re-parsing any prelude source.
    #[must_use]
    pub fn to_prelude_config(&self, interner: &mut StringInterner) -> PreludeConfig {
        let mut cfg = PreludeConfig::standard(interner);
        for unit in &self.units {
            for ty_name in &unit.public_types {
                let sym = interner.intern(ty_name);
                if unit.public_structs.binary_search(ty_name).is_ok() {
                    cfg.add_unit_struct(sym);
                } else {
                    cfg.add_unit_type(sym);
                }
            }
            for val_name in &unit.public_values {
                cfg.add_unit_value(interner.intern(val_name));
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

    /// Computes the sorted, deduplicated transitive declaration closure reachable
    /// from `seeds` in iterative `O(V + E)` time over precomputed `deps` edges.
    pub fn collect_transitive_decls<'a>(
        &self,
        seeds: impl IntoIterator<Item = &'a str>,
        out: &mut Vec<u32>,
    ) {
        out.clear();
        let mut visited = vec![false; self.decls.len()];
        let mut queue = VecDeque::new();
        for name in seeds {
            for &decl_idx in self.lookup_decls(name) {
                let slot = decl_idx as usize;
                if slot < visited.len() && !visited[slot] {
                    visited[slot] = true;
                    queue.push_back(decl_idx);
                }
            }
        }
        while let Some(cur) = queue.pop_front() {
            out.push(cur);
            if let Some(decl) = self.decls.get(cur as usize) {
                for &dep in &decl.deps {
                    let slot = dep as usize;
                    if slot < visited.len() && !visited[slot] {
                        visited[slot] = true;
                        queue.push_back(dep);
                    }
                }
            }
        }
        out.sort_unstable();
    }
}

/// Compiles the full precompiled [`PreludeInterface`] for all 9 embedded
/// standard Zed prelude units (`zed/prelude/*.zed`).
#[must_use]
pub fn build_embedded_prelude_interface() -> PreludeInterface {
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 0);
    PreludeInterface::from_loaded(&loaded, &interner)
}

fn mark_flags(lookup: &mut FastHashMap<String, ExportMeta>, names: &[String], flag: u8) {
    for name in names {
        if let Some(meta) = lookup.get_mut(name.as_str()) {
            meta.flags |= flag;
        } else {
            lookup.insert(
                name.clone(),
                ExportMeta {
                    flags: flag,
                    decl_start: 0,
                    decl_len: 0,
                },
            );
        }
    }
}
