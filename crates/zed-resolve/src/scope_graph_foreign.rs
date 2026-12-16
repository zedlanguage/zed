//! Cross-language `@foreign` FFI Scope Graph interface (EVCS 2023 Scope Graphs,
//! `docs/TODO.md §10.2`).
//!
//! Models imported `@foreign` C/Wasm/GPU ABI declarations as read-only external scope nodes
//! carrying pinned ABI signatures (`ForeignAbiSig`) so name resolution, capture-avoiding
//! rename, hover/go-to-definition, and `zedc abi` share one unified cross-language interface.

#![forbid(unsafe_code)]

use zed_ds::Arena;
use zed_intern::{StringInterner, SymId};
use zed_span::Span;
use zed_syntax::ast::{Annot, AstArena, Decl, DeclId, Expr, Param, Type, TypeId};

use crate::model::{DefId, DefInfo, ScopeId};

/// Target cross-language ABI class for an external `@foreign` scope node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ForeignAbiKind {
    /// Native C ABI (`extern "C"` / shared library / archive).
    C,
    /// WebAssembly host/import ABI (`wasm32-wasi` / Wasm component imports).
    Wasm,
    /// GPU device intrinsic / kernel ABI (`cuda` / `spirv` / `metal`).
    Gpu,
}

impl ForeignAbiKind {
    /// Canonical lowercase tag used in hover cards, diagnostics, and `zedc abi`.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::C => "c",
            Self::Wasm => "wasm",
            Self::Gpu => "gpu",
        }
    }

    /// Parses an explicit ABI label (`"c"`, `"wasm"`, `"wasi"`, `"gpu"`, `"cuda"`, `"spirv"`, `"metal"`).
    #[must_use]
    pub fn from_label(raw: &str) -> Option<Self> {
        match raw.trim().to_ascii_lowercase().as_str() {
            "c" | "cabi" | "sysv" | "win64" => Some(Self::C),
            "wasm" | "wasi" => Some(Self::Wasm),
            "gpu" | "cuda" | "spirv" | "metal" | "wgsl" => Some(Self::Gpu),
            _ => None,
        }
    }

    /// Infers ABI kind from logical library name when no explicit `abi:` argument is given.
    #[must_use]
    pub fn infer_from_library(library: &str) -> Self {
        let lower = library.to_ascii_lowercase();
        if lower.starts_with("wasi") || lower.starts_with("wasm") || lower.contains("wasm") {
            Self::Wasm
        } else if lower.starts_with("cuda")
            || lower.starts_with("spirv")
            || lower.starts_with("metal")
            || lower.starts_with("gpu")
        {
            Self::Gpu
        } else {
            Self::C
        }
    }
}

/// Pinned cross-language ABI signature attached to a read-only external `@foreign` scope node.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ForeignAbiSig {
    /// Logical foreign library name (`@foreign("lib", ...)`).
    pub library: String,
    /// Pinned external ABI symbol name (`@foreign("lib", "sym")`, defaulting to local name).
    pub symbol: String,
    /// Cross-language ABI class (`c`, `wasm`, or `gpu`).
    pub abi: ForeignAbiKind,
    /// Pinned parameter type descriptors in source order.
    pub params: Vec<String>,
    /// Pinned return type descriptor (`"()"` when omitted).
    pub ret: String,
    /// Whether `isolate: true` out-of-process sandboxing is declared.
    pub isolated: bool,
    /// Always `true` for external `@foreign` scope nodes (forbids rename mutation).
    pub read_only: bool,
}

impl ForeignAbiSig {
    /// Renders a canonical human-readable cross-language ABI signature summary.
    #[must_use]
    pub fn format_signature(&self) -> String {
        let iso = if self.isolated { ", isolate" } else { "" };
        format!(
            "@foreign(\"{}\", \"{}\") [{}{}, read-only] ({}) -> {}",
            self.library,
            self.symbol,
            self.abi.as_str(),
            iso,
            self.params.join(", "),
            self.ret
        )
    }
}

/// Read-only external scope node persisted in [`crate::ScopeGraph`] for an imported `@foreign`
/// declaration (EVCS 2023 cross-language scope interface).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ForeignScopeNode {
    /// Resolved definition handle in the importing unit.
    pub def_id: DefId,
    /// Lexical scope containing the declaration.
    pub scope: ScopeId,
    /// Surface identifier bound in the importing unit.
    pub local_name: SymId,
    /// Pinned cross-language ABI signature.
    pub sig: ForeignAbiSig,
    /// Declaration source span.
    pub span: Span,
}

/// Extracts all `@foreign(...)` declarations from `top_decls` into deterministic
/// read-only [`ForeignScopeNode`] entries for [`crate::ScopeGraph`].
#[must_use]
pub(crate) fn extract_foreign_scope_nodes(
    arena: &AstArena,
    top_decls: &[DeclId],
    decl_def: impl Fn(DeclId) -> Option<DefId>,
    defs: &Arena<DefId, DefInfo>,
    interner: &StringInterner,
) -> Vec<ForeignScopeNode> {
    let mut nodes = Vec::new();
    for &raw_id in top_decls {
        let (annots, inner_id) = peel_annotations(arena, raw_id);
        let Some(foreign_annot) = annots
            .iter()
            .find(|a| interner.resolve(a.name) == Some("foreign"))
        else {
            continue;
        };
        let Some(def_id) = decl_def(inner_id).or_else(|| decl_def(raw_id)) else {
            continue;
        };
        let Some(info) = defs.get(def_id) else {
            continue;
        };
        let local_str = interner.resolve(info.name).unwrap_or("");
        let sig = build_foreign_sig(arena, inner_id, foreign_annot, local_str, interner);
        nodes.push(ForeignScopeNode {
            def_id,
            scope: info.scope,
            local_name: info.name,
            sig,
            span: info.span,
        });
    }
    nodes
}

fn peel_annotations(arena: &AstArena, mut decl_id: DeclId) -> (Vec<&Annot>, DeclId) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated {
        annots: layer,
        decl,
    }) = arena.decl(decl_id)
    {
        annots.extend(layer.iter());
        decl_id = *decl;
    }
    (annots, decl_id)
}

fn build_foreign_sig(
    arena: &AstArena,
    inner_id: DeclId,
    annot: &Annot,
    local_name: &str,
    interner: &StringInterner,
) -> ForeignAbiSig {
    let mut pos_strings = Vec::new();
    let mut explicit_lib = None;
    let mut explicit_sym = None;
    let mut explicit_abi = None;
    let mut isolated = false;
    for arg in &annot.args {
        let key = arg.label.and_then(|s| interner.resolve(s));
        let val_str = arg
            .value
            .and_then(|eid| expr_string_or_atom(arena, eid, interner));
        match key {
            Some("library" | "lib") => {
                if let Some(s) = val_str {
                    explicit_lib = Some(s);
                }
            }
            Some("symbol") => {
                if let Some(s) = val_str {
                    explicit_sym = Some(s);
                }
            }
            Some("abi") => {
                if let Some(lbl) = val_str.as_deref() {
                    explicit_abi = ForeignAbiKind::from_label(lbl);
                }
            }
            Some("isolate") => {
                if let Some(eid) = arg.value
                    && matches!(arena.expr(eid), Some(Expr::Bool(true)))
                {
                    isolated = true;
                }
            }
            None => {
                if let Some(s) = val_str {
                    pos_strings.push(s);
                }
            }
            _ => {}
        }
    }
    let library = explicit_lib
        .or_else(|| pos_strings.first().cloned())
        .unwrap_or_else(|| "c".to_owned());
    let symbol = explicit_sym
        .or_else(|| pos_strings.get(1).cloned())
        .unwrap_or_else(|| local_name.to_owned());
    let abi = explicit_abi.unwrap_or_else(|| ForeignAbiKind::infer_from_library(&library));
    let (params, ret) = extract_decl_sig_types(arena, inner_id, interner);
    ForeignAbiSig {
        library,
        symbol,
        abi,
        params,
        ret,
        isolated,
        read_only: true,
    }
}

fn expr_string_or_atom(
    arena: &AstArena,
    eid: zed_syntax::ast::ExprId,
    interner: &StringInterner,
) -> Option<String> {
    match arena.expr(eid)? {
        Expr::String(sym) => {
            let raw = interner.resolve(*sym)?;
            Some(
                zed_syntax::decode_string_literal(raw)
                    .unwrap_or_else(|| raw.trim_matches('"').to_owned()),
            )
        }
        Expr::Atom(sym) | Expr::Name(sym) => Some(interner.resolve(*sym)?.to_owned()),
        _ => None,
    }
}

fn extract_decl_sig_types(
    arena: &AstArena,
    inner_id: DeclId,
    interner: &StringInterner,
) -> (Vec<String>, String) {
    match arena.decl(inner_id) {
        Some(Decl::Function { params, ret_ty, .. }) => {
            let ps = params
                .iter()
                .map(|p| render_param(arena, p, interner))
                .collect();
            let ret = ret_ty.map_or_else(|| "()".to_owned(), |t| render_type(arena, t, interner));
            (ps, ret)
        }
        Some(Decl::Signature { ty, .. }) => (Vec::new(), render_type(arena, *ty, interner)),
        Some(Decl::Struct { name, .. }) => (
            Vec::new(),
            format!("struct {}", interner.resolve(*name).unwrap_or("_")),
        ),
        _ => (Vec::new(), "()".to_owned()),
    }
}

fn render_param(arena: &AstArena, param: &Param, interner: &StringInterner) -> String {
    let name = interner.resolve(param.name).unwrap_or("_");
    match param.ty {
        Some(tid) => format!("{name}: {}", render_type(arena, tid, interner)),
        None => format!("{name}: _"),
    }
}

fn render_type(arena: &AstArena, tid: TypeId, interner: &StringInterner) -> String {
    let Some(ty) = arena.ty(tid) else {
        return "_".to_owned();
    };
    match ty {
        Type::Name(path) => path
            .iter()
            .filter_map(|s| interner.resolve(*s))
            .collect::<Vec<_>>()
            .join("."),
        Type::Apply { path, .. } => {
            let base = path
                .iter()
                .filter_map(|s| interner.resolve(*s))
                .collect::<Vec<_>>()
                .join(".");
            format!("{base}(...)")
        }
        Type::Atom(sym) => format!("#{}", interner.resolve(*sym).unwrap_or("")),
        Type::Infer => "_".to_owned(),
        Type::Hole => "?".to_owned(),
        _ => "abi_type".to_owned(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_span::FileId;

    #[test]
    fn foreign_abi_kind_label_and_inference_cover_all_variants() {
        assert_eq!(ForeignAbiKind::C.as_str(), "c");
        assert_eq!(ForeignAbiKind::Wasm.as_str(), "wasm");
        assert_eq!(ForeignAbiKind::Gpu.as_str(), "gpu");

        assert_eq!(ForeignAbiKind::from_label("c"), Some(ForeignAbiKind::C));
        assert_eq!(ForeignAbiKind::from_label("Win64"), Some(ForeignAbiKind::C));
        assert_eq!(
            ForeignAbiKind::from_label("wasi"),
            Some(ForeignAbiKind::Wasm)
        );
        assert_eq!(
            ForeignAbiKind::from_label("CUDA"),
            Some(ForeignAbiKind::Gpu)
        );
        assert_eq!(ForeignAbiKind::from_label("unknown"), None);

        assert_eq!(
            ForeignAbiKind::infer_from_library("wasi_snapshot_preview1"),
            ForeignAbiKind::Wasm
        );
        assert_eq!(
            ForeignAbiKind::infer_from_library("cuda_runtime"),
            ForeignAbiKind::Gpu
        );
        assert_eq!(
            ForeignAbiKind::infer_from_library("libm"),
            ForeignAbiKind::C
        );

        let sig = ForeignAbiSig {
            library: "libm".to_owned(),
            symbol: "sin".to_owned(),
            abi: ForeignAbiKind::C,
            params: vec!["x: f64".to_owned()],
            ret: "f64".to_owned(),
            isolated: true,
            read_only: true,
        };
        assert!(sig.format_signature().contains("[c, isolate, read-only]"));
    }

    #[test]
    fn foreign_sig_extraction_covers_decl_and_type_variants() {
        use crate::{PreludeConfig, resolve_unit};
        use zed_syntax::parse_module;

        let src = r#"
@foreign("libgpu", "kern", abi: #gpu, isolate: true, extra: 1)
kern(x: Vec(int), y) = x;

@foreign("wasi_preview1")
struct WasiHandle { fd: int }

@foreign("libm")
sig_only: #ok;

@foreign("libm")
tuple_fn(a: (int, int)) -> _ = a;

@foreign(lib: "libssl", symbol: "SHA256_Init")
sha_init(ctx: int) -> int = ctx;

@foreign(library: "wasi_preview1", symbol: "fd_read", abi: "wasi")
wasi_read(fd: int) -> int = fd;
"#;
        let mut interner = StringInterner::new();
        let parsed = parse_module(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
        let prel = PreludeConfig::standard(&mut interner);
        let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prel);
        let foreign = resolved.scope_graph().foreign_nodes();
        assert!(foreign.len() >= 5, "foreign nodes: {foreign:?}");
        assert!(
            foreign
                .iter()
                .any(|n| n.sig.library == "libssl" && n.sig.symbol == "SHA256_Init")
        );
        assert!(foreign.iter().any(|n| n.sig.library == "wasi_preview1"
            && n.sig.symbol == "fd_read"
            && n.sig.abi == ForeignAbiKind::Wasm));
        assert!(foreign.iter().any(|n| n.sig.abi == ForeignAbiKind::Gpu
            && n.sig.isolated
            && n.sig.params.iter().any(|p| p.contains("Vec(...)"))
            && n.sig.params.iter().any(|p| p.ends_with(": _"))));
        assert!(
            foreign
                .iter()
                .any(|n| n.sig.abi == ForeignAbiKind::Wasm && n.sig.ret == "struct WasiHandle")
        );
        assert!(
            foreign
                .iter()
                .any(|n| n.sig.params.iter().any(|p| p.contains("abi_type")) && n.sig.ret == "_")
        );

        // Cover Type::Hole, Type::Atom, non-string/atom expr, and fallback branches directly.
        let mut arena = parsed.arena;
        let t_hole = arena.alloc_type(Type::Hole, Span::synthetic());
        let t_atom = arena.alloc_type(Type::Atom(interner.intern("ok")), Span::synthetic());
        assert_eq!(render_type(&arena, t_hole, &interner), "?");
        assert_eq!(render_type(&arena, t_atom, &interner), "#ok");
        assert_eq!(render_type(&arena, TypeId(999_999), &interner), "_");
        let e_int = arena.alloc_expr(Expr::Int(interner.intern("1")), Span::synthetic());
        assert_eq!(expr_string_or_atom(&arena, e_int, &interner), None);
        let sig_decl = arena.alloc_decl(
            Decl::Signature {
                name: interner.intern("sig_sym"),
                ty: t_atom,
                local: false,
            },
            Span::synthetic(),
        );
        assert_eq!(
            extract_decl_sig_types(&arena, sig_decl, &interner),
            (Vec::new(), "#ok".to_owned())
        );
        assert_eq!(
            extract_decl_sig_types(&arena, DeclId(999_999), &interner).1,
            "()"
        );
        let empty_annot = Annot {
            name: interner.intern("foreign"),
            args: Vec::new(),
            has_parens: false,
            span: Span::synthetic(),
        };
        let def_sig = build_foreign_sig(&arena, sig_decl, &empty_annot, "fallback_fn", &interner);
        assert_eq!(def_sig.library, "c");
        assert_eq!(def_sig.symbol, "fallback_fn");
        assert!(def_sig.format_signature().contains("[c, read-only]"));

        // Exercise fallback decl_def(raw_id) and missing defs.get(def_id) paths.
        let ann_decl = arena.alloc_decl(
            Decl::Annotated {
                annots: vec![empty_annot],
                decl: sig_decl,
            },
            Span::synthetic(),
        );
        let mut defs: Arena<DefId, DefInfo> = Arena::new();
        let kept_def = defs.push(DefInfo {
            name: interner.intern("fallback_fn"),
            kind: crate::model::DefKind::Func,
            visibility: crate::model::Visibility::Public,
            unit: crate::model::UnitId(0),
            scope: ScopeId(0),
            span: Span::synthetic(),
            is_top: true,
        });
        let found = extract_foreign_scope_nodes(
            &arena,
            &[ann_decl],
            |d| (d == ann_decl).then_some(kept_def),
            &defs,
            &interner,
        );
        assert_eq!(found.len(), 1);
        let skipped = extract_foreign_scope_nodes(
            &arena,
            &[ann_decl],
            |_| Some(DefId(999)),
            &defs,
            &interner,
        );
        assert!(skipped.is_empty());
    }
}
