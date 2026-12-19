//! Cross-Language FFI Scope Graphs (`EVCS 2023`, `docs/TODO.md §10.2`): read-only external
//! C/Wasm/GPU ABI header scope nodes shared by hover, go-to-def, rename, and `zedc abi`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_span::Span;

use crate::lookup::ResolvedUnit;
use crate::model::{DefId, Resolution, ScopeId};
use crate::scope_graph::RenameCaptureConflict;
use crate::scope_graph_foreign::{ForeignAbiKind, ForeignAbiSig, ForeignScopeNode};

/// Typed handle for a read-only external ABI header/module scope node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FfiHeaderScopeId(pub u32);

/// Typed handle for a pinned external `@foreign` ABI symbol node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FfiSymbolNodeId(pub u32);

/// Directed labeled edge kind in the cross-language FFI Scope Graph (`EVCS 2023`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FfiEdgeKind {
    /// Lexical Zed scope imports a read-only external ABI header/module scope.
    ImportHeader,
    /// External ABI header scope declares a pinned external ABI symbol.
    Declares,
    /// Local Zed `@foreign` binding links a [`DefId`] to its external ABI symbol.
    BindsForeign,
    /// Local Zed expression or type reference resolves to an external ABI symbol.
    References,
}

/// Directed edge connecting Zed lexical scopes/definitions and external FFI scope nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FfiScopeEdge {
    /// Edge label (`ImportHeader`, `Declares`, `BindsForeign`, or `References`).
    pub kind: FfiEdgeKind,
    /// Target external header scope node.
    pub header: FfiHeaderScopeId,
    /// Target external ABI symbol node, when applicable.
    pub symbol: Option<FfiSymbolNodeId>,
    /// Source span associated with the edge.
    pub span: Span,
}

/// Read-only external scope node modeling an imported C, Wasm, or GPU ABI header/module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiHeaderScope {
    /// Dense node identifier inside [`FfiScopeGraph`].
    pub id: FfiHeaderScopeId,
    /// Logical foreign library or module name.
    pub library: String,
    /// Canonical read-only external header URI (e.g., `"ffi://c/c.h"`).
    pub header_uri: String,
    /// Target ABI class (`c`, `wasm`, or `gpu`).
    pub abi: ForeignAbiKind,
    /// Always `true`: external ABI header scopes cannot be mutated by local refactors.
    pub read_only: bool,
    /// Content-addressed BLAKE3 digest pinning all declared ABI signatures in this header.
    pub pinned_digest: Digest,
    /// External symbol nodes declared in this header scope in declaration order.
    pub symbols: Vec<FfiSymbolNodeId>,
}

/// Read-only external ABI symbol node owned by an [`FfiHeaderScope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiSymbolNode {
    /// Dense symbol identifier inside [`FfiScopeGraph`].
    pub id: FfiSymbolNodeId,
    /// Owning read-only external header scope node.
    pub header: FfiHeaderScopeId,
    /// Local Zed definition bound to this external ABI symbol.
    pub def_id: DefId,
    /// Lexical Zed scope containing the `@foreign` declaration.
    pub scope: ScopeId,
    /// Local Zed surface identifier name.
    pub local_name: String,
    /// Pinned cross-language ABI signature.
    pub sig: ForeignAbiSig,
    /// Content-addressed BLAKE3 digest pinning this symbol's ABI signature.
    pub pinned_digest: Digest,
    /// Number of resolved local references targeting this external symbol.
    pub ref_count: u32,
    /// Source span of the `@foreign` declaration.
    pub span: Span,
}

/// Structured cross-language hover payload produced by [`FfiScopeGraph`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiHoverCard {
    /// Canonical read-only external header URI.
    pub header_uri: String,
    /// Target ABI class (`c`, `wasm`, or `gpu`).
    pub abi: ForeignAbiKind,
    /// Always `true` for external `@foreign` symbols.
    pub read_only: bool,
    /// Short lowercase hex prefix of the pinned BLAKE3 ABI digest.
    pub pinned_digest_hex: String,
    /// Canonical single-line ABI signature string.
    pub signature: String,
    /// Formatted Markdown hover body shared by IDE/LSP hover.
    pub markdown: String,
}

/// Zero-allocation go-to-definition target pointing to a read-only external FFI scope node.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FfiDefinitionTarget<'a> {
    /// Owning read-only external ABI header scope node.
    pub header: &'a FfiHeaderScope,
    /// Pinned external `@foreign` ABI symbol node.
    pub symbol: &'a FfiSymbolNode,
}

/// Outcome of a capture-safe rename check against [`FfiScopeGraph`] and [`crate::ScopeGraphView`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FfiRenameDecision {
    /// Rename is capture-free and does not mutate any read-only external ABI symbol.
    Allowed,
    /// Target is a read-only external `@foreign` ABI symbol and cannot be renamed.
    RejectedReadOnlyExternal {
        /// Canonical read-only external header URI.
        header_uri: String,
        /// Pinned external ABI symbol name.
        symbol: String,
        /// Target ABI class.
        abi: ForeignAbiKind,
    },
    /// Renaming a local Zed binding would capture or collide with another binding in scope.
    RejectedCaptureConflict {
        /// Exact capture/shadowing conflict witness from [`crate::ScopeGraphView`].
        conflict: RenameCaptureConflict,
        /// `true` when the conflicting binding is an imported `@foreign` symbol.
        collides_with_foreign: bool,
    },
}

/// Borrowed `zedc abi` record emitted directly from [`FfiScopeGraph`].
pub type FfiAbiEntry<'a> = FfiDefinitionTarget<'a>;

/// Unified `O(V + E)` Cross-Language FFI Scope Graph (`EVCS 2023`) shared by
/// hover, go-to-definition, capture-safe rename, and `zedc abi`.
#[derive(Clone, Debug, Default)]
pub struct FfiScopeGraph {
    headers: Vec<FfiHeaderScope>,
    symbols: Vec<FfiSymbolNode>,
    edges: Vec<FfiScopeEdge>,
    header_by_key: FastHashMap<(String, ForeignAbiKind), FfiHeaderScopeId>,
    symbol_by_def: FastHashMap<DefId, FfiSymbolNodeId>,
    symbol_by_key: FastHashMap<(String, String), FfiSymbolNodeId>,
}

impl FfiScopeGraph {
    /// Builds an [`FfiScopeGraph`] from a resolved unit in strictly `O(V + E)` time.
    #[must_use]
    pub fn from_resolved(resolved: &ResolvedUnit, interner: &StringInterner) -> Self {
        let foreign_nodes = resolved.scope_graph().foreign_nodes();
        let mut graph = Self::default();
        graph.symbols.reserve(foreign_nodes.len());
        graph.edges.reserve(foreign_nodes.len() * 3);
        for node in foreign_nodes {
            graph.insert_foreign_node(node, interner);
        }
        graph.record_reference_edges(resolved);
        graph.finalize_header_digests();
        graph
    }

    fn insert_foreign_node(&mut self, node: &ForeignScopeNode, interner: &StringInterner) {
        let header = self.intern_header(&node.sig.library, node.sig.abi, node.span);
        let id = FfiSymbolNodeId(u32::try_from(self.symbols.len()).unwrap_or(u32::MAX));
        let local_name = interner.resolve(node.local_name).unwrap_or("").to_owned();
        let pinned_digest = compute_symbol_digest(&node.sig);
        self.symbols.push(FfiSymbolNode {
            id,
            header,
            def_id: node.def_id,
            scope: node.scope,
            local_name,
            sig: node.sig.clone(),
            pinned_digest,
            ref_count: 0,
            span: node.span,
        });
        self.headers[header.0 as usize].symbols.push(id);
        self.symbol_by_def.insert(node.def_id, id);
        self.symbol_by_key
            .entry((node.sig.library.clone(), node.sig.symbol.clone()))
            .or_insert(id);
        self.push_edge(FfiEdgeKind::Declares, header, Some(id), node.span);
        self.push_edge(FfiEdgeKind::BindsForeign, header, Some(id), node.span);
    }

    fn intern_header(
        &mut self,
        library: &str,
        abi: ForeignAbiKind,
        span: Span,
    ) -> FfiHeaderScopeId {
        let key = (library.to_owned(), abi);
        if let Some(&existing) = self.header_by_key.get(&key) {
            return existing;
        }
        let id = FfiHeaderScopeId(u32::try_from(self.headers.len()).unwrap_or(u32::MAX));
        self.headers.push(FfiHeaderScope {
            id,
            library: library.to_owned(),
            header_uri: canonical_header_uri(library, abi),
            abi,
            read_only: true,
            pinned_digest: Digest::ZERO,
            symbols: Vec::new(),
        });
        self.header_by_key.insert(key, id);
        self.push_edge(FfiEdgeKind::ImportHeader, id, None, span);
        id
    }

    fn push_edge(
        &mut self,
        kind: FfiEdgeKind,
        header: FfiHeaderScopeId,
        symbol: Option<FfiSymbolNodeId>,
        span: Span,
    ) {
        self.edges.push(FfiScopeEdge {
            kind,
            header,
            symbol,
            span,
        });
    }

    fn record_reference_edges(&mut self, resolved: &ResolvedUnit) {
        if self.symbol_by_def.is_empty() {
            return;
        }
        let expr_r = resolved.expr_resolutions().map(|(_, r)| *r);
        let type_r = resolved.type_resolutions().map(|(_, r)| *r);
        for res in expr_r.chain(type_r) {
            let def_id = match res {
                Resolution::Single(d) => d,
                Resolution::Overload(oid) => {
                    let mut it = resolved.overload_candidates(oid).iter().copied();
                    match (it.next(), it.next()) {
                        (Some(only), None) => only,
                        _ => continue,
                    }
                }
                Resolution::Ufcs { .. } | Resolution::UnitQual(_) | Resolution::Error => continue,
            };
            let Some(&sym_id) = self.symbol_by_def.get(&def_id) else {
                continue;
            };
            let n = &mut self.symbols[sym_id.0 as usize];
            n.ref_count = n.ref_count.saturating_add(1);
            let (header, span) = (n.header, n.span);
            self.push_edge(FfiEdgeKind::References, header, Some(sym_id), span);
        }
    }

    fn finalize_header_digests(&mut self) {
        for hdr in &mut self.headers {
            let mut h = Hasher::new(Domain::Module);
            h.write_str("ffi-header-scope-v1");
            h.write_str(&hdr.header_uri);
            h.write_str(hdr.abi.as_str());
            h.write_slice(&hdr.symbols, |w, &sid| {
                w.write_digest(self.symbols[sid.0 as usize].pinned_digest);
            });
            hdr.pinned_digest = h.finish();
        }
    }
    /// All read-only external header scope nodes in declaration order.
    #[must_use]
    pub fn headers(&self) -> &[FfiHeaderScope] {
        &self.headers
    }
    /// All pinned external ABI symbol nodes in declaration order.
    #[must_use]
    pub fn symbols(&self) -> &[FfiSymbolNode] {
        &self.symbols
    }
    /// All directed edges in the FFI Scope Graph.
    #[must_use]
    pub fn edges(&self) -> &[FfiScopeEdge] {
        &self.edges
    }

    /// Looks up a header scope by `(library, abi)` in `O(1)` time.
    #[must_use]
    pub fn lookup_header(&self, library: &str, abi: ForeignAbiKind) -> Option<&FfiHeaderScope> {
        self.headers
            .get(self.header_by_key.get(&(library.to_owned(), abi))?.0 as usize)
    }

    /// Looks up an external symbol node by local [`DefId`] in `O(1)` zero-allocation time.
    #[must_use]
    pub fn symbol_for_def(&self, def_id: DefId) -> Option<&FfiSymbolNode> {
        self.symbols
            .get(self.symbol_by_def.get(&def_id)?.0 as usize)
    }

    /// Looks up an external symbol node by `(library, symbol)` in `O(1)` time.
    #[must_use]
    pub fn lookup_symbol(&self, library: &str, symbol: &str) -> Option<&FfiSymbolNode> {
        self.symbols.get(
            self.symbol_by_key
                .get(&(library.to_owned(), symbol.to_owned()))?
                .0 as usize,
        )
    }

    /// Builds a structured cross-language hover card for `def_id`.
    #[must_use]
    pub fn hover_for_def(&self, def_id: DefId) -> Option<FfiHoverCard> {
        let node = self.symbol_for_def(def_id)?;
        let hdr = self.headers.get(node.header.0 as usize)?;
        let signature = node.sig.format_signature();
        let pinned_digest_hex = node.pinned_digest.to_short_hex();
        let uri = &hdr.header_uri;
        let abi_s = node.sig.abi.as_str();
        let markdown = format!(
            "```zed\n{signature}\n```\nExternal read-only header: `{uri}` \
             (abi: `{abi_s}`, pin: `{pinned_digest_hex}`)"
        );
        Some(FfiHoverCard {
            header_uri: hdr.header_uri.clone(),
            abi: node.sig.abi,
            read_only: node.sig.read_only,
            pinned_digest_hex,
            signature,
            markdown,
        })
    }

    /// Resolves go-to-definition for `def_id` to its external header scope in `O(1)` zero-alloc.
    #[must_use]
    pub fn goto_def_for_def(&self, def_id: DefId) -> Option<FfiDefinitionTarget<'_>> {
        let symbol = self.symbol_for_def(def_id)?;
        let header = self.headers.get(symbol.header.0 as usize)?;
        Some(FfiDefinitionTarget { header, symbol })
    }

    /// Checks capture-safe rename against read-only external `@foreign` scope boundaries.
    #[must_use]
    pub fn check_rename(
        &self,
        resolved: &ResolvedUnit,
        scope: ScopeId,
        target_def: DefId,
        new_name: SymId,
    ) -> FfiRenameDecision {
        if let Some(node) = self.symbol_for_def(target_def) {
            let hdr = &self.headers[node.header.0 as usize];
            return FfiRenameDecision::RejectedReadOnlyExternal {
                header_uri: hdr.header_uri.clone(),
                symbol: node.sig.symbol.clone(),
                abi: node.sig.abi,
            };
        }
        if let Some(conflict) = resolved
            .scope_graph()
            .would_capture_rename(scope, target_def, new_name)
        {
            let foreign = conflict
                .conflict_def
                .is_some_and(|d| self.symbol_by_def.contains_key(&d));
            return FfiRenameDecision::RejectedCaptureConflict {
                conflict,
                collides_with_foreign: foreign,
            };
        }
        FfiRenameDecision::Allowed
    }

    /// Returns the borrowed `zedc abi` entry for `def_id` in `O(1)` zero-allocation time.
    #[must_use]
    pub fn abi_entry_for_def(&self, def_id: DefId) -> Option<FfiAbiEntry<'_>> {
        self.goto_def_for_def(def_id)
    }

    /// Returns all pinned `zedc abi` entries across every external header scope in `O(V)` time.
    #[must_use]
    pub fn abi_entries(&self) -> Vec<FfiAbiEntry<'_>> {
        self.symbols
            .iter()
            .filter_map(|n| self.abi_entry_for_def(n.def_id))
            .collect()
    }

    /// Renders a deterministic `O(V + E)` JSON manifest of the FFI Scope Graph for `zedc abi`.
    #[must_use]
    pub fn render_abi_scope_json(&self) -> String {
        let mut out = String::with_capacity(128 + self.symbols.len() * 192);
        let _ = write!(
            out,
            "{{\"schema\":\"zed.ffi_scope_graph.v1\",\"edge_count\":{},\"headers\":[",
            self.edges.len()
        );
        for (i, h) in self.headers.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let (u, l, a, d, c) = (
                json_escape(&h.header_uri),
                json_escape(&h.library),
                h.abi.as_str(),
                h.pinned_digest.to_hex(),
                h.symbols.len(),
            );
            let _ = write!(
                out,
                "{{\"uri\":\"{u}\",\"library\":\"{l}\",\"abi\":\"{a}\",\
                 \"read_only\":true,\"pinned_digest\":\"{d}\",\"symbol_count\":{c}}}"
            );
        }
        out.push_str("],\"symbols\":[");
        for (i, n) in self.symbols.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            let u = json_escape(&self.headers[n.header.0 as usize].header_uri);
            let (l, s, ln, r) = (
                json_escape(&n.sig.library),
                json_escape(&n.sig.symbol),
                json_escape(&n.local_name),
                json_escape(&n.sig.ret),
            );
            let (a, iso) = (n.sig.abi.as_str(), n.sig.isolated);
            let _ = write!(
                out,
                "{{\"header_uri\":\"{u}\",\"library\":\"{l}\",\"symbol\":\"{s}\",\
                 \"local_name\":\"{ln}\",\"abi\":\"{a}\",\"isolated\":{iso},\
                 \"read_only\":true,\"ret\":\"{r}\",\"params\":["
            );
            for (pi, p) in n.sig.params.iter().enumerate() {
                if pi > 0 {
                    out.push(',');
                }
                let _ = write!(out, "\"{}\"", json_escape(p));
            }
            let _ = write!(
                out,
                "],\"ref_count\":{},\"pinned_digest\":\"{}\"}}",
                n.ref_count,
                n.pinned_digest.to_hex()
            );
        }
        out.push_str("]}");
        out
    }
}

/// Computes the canonical read-only external header URI for `(library, abi)`.
#[must_use]
pub fn canonical_header_uri(library: &str, abi: ForeignAbiKind) -> String {
    let a = abi.as_str();
    if library.ends_with(".h") || library.ends_with(".wit") || library.ends_with(".wgsl") {
        return format!("ffi://{a}/{library}");
    }
    let ext = if abi == ForeignAbiKind::Wasm {
        "wit"
    } else {
        "h"
    };
    format!("ffi://{a}/{library}.{ext}")
}

fn compute_symbol_digest(sig: &ForeignAbiSig) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str("ffi-symbol-v1");
    h.write_str(&sig.library);
    h.write_str(&sig.symbol);
    h.write_str(sig.abi.as_str());
    h.write_bool(sig.isolated);
    h.write_bool(sig.read_only);
    h.write_slice(&sig.params, |w, p| w.write_str(p));
    h.write_str(&sig.ret);
    h.finish()
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out
}
