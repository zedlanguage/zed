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
    let mut explicit_abi = None;
    let mut isolated = false;
    for arg in &annot.args {
        let key = arg.label.and_then(|s| interner.resolve(s));
        let val_str = arg
            .value
            .and_then(|eid| expr_string_or_atom(arena, eid, interner));
        match key {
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
    let library = pos_strings
        .first()
        .cloned()
        .unwrap_or_else(|| "c".to_owned());
    let symbol = pos_strings
        .get(1)
        .cloned()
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
        Expr::String(sym) => Some(interner.resolve(*sym)?.trim_matches('"').to_owned()),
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
    use zed_syntax::ast::{AnnotArg, ExprId};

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
        let mut interner = StringInterner::new();
        let mut arena = AstArena::new();
        let span = Span::new(FileId::from_raw(0), 0, 1);

        let s_foreign = interner.intern("foreign");
        let s_abi = interner.intern("abi");
        let s_iso = interner.intern("isolate");
        let s_other = interner.intern("other");
        let s_gpu = interner.intern("gpu");
        let s_vec = interner.intern("Vec");
        let s_int = interner.intern("int");
        let s_ok = interner.intern("ok");
        let s_foo = interner.intern("foo");
        let s_bar = interner.intern("bar");
        let s_x = interner.intern("x");
        let s_y = interner.intern("y");

        let t_name = arena.alloc_ty(Type::Name(vec![s_int]));
        let t_apply = arena.alloc_ty(Type::Apply {
            path: vec![s_vec],
            args: vec![t_name],
        });
        let t_atom = arena.alloc_ty(Type::Atom(s_ok));
        let t_infer = arena.alloc_ty(Type::Infer);
        let t_hole = arena.alloc_ty(Type::Hole);
        let t_tuple = arena.alloc_ty(Type::Tuple(vec![t_name]));

        assert_eq!(render_type(&arena, t_apply, &interner), "Vec(...)");
        assert_eq!(render_type(&arena, t_atom, &interner), "#ok");
        assert_eq!(render_type(&arena, t_infer, &interner), "_");
        assert_eq!(render_type(&arena, t_hole, &interner), "?");
        assert_eq!(render_type(&arena, t_tuple, &interner), "abi_type");

        let e_abi = arena.alloc_expr(Expr::Atom(s_gpu), span);
        let e_true = arena.alloc_expr(Expr::Bool(true), span);
        let e_num = arena.alloc_expr(Expr::Int(interner.intern("1")), span);
        assert_eq!(expr_string_or_atom(&arena, e_num, &interner), None);

        let fn_decl = arena.alloc_decl(
            Decl::Function {
                name: s_foo,
                params: vec![
                    Param {
                        name: s_x,
                        ty: Some(t_name),
                        default: None,
                        span,
                    },
                    Param {
                        name: s_y,
                        ty: None,
                        default: None,
                        span,
                    },
                ],
                ret_ty: None,
                where_clause: Vec::new(),
                body: ExprId::from_raw(0),
            },
            span,
        );
        let sig_decl = arena.alloc_decl(
            Decl::Signature {
                name: s_foo,
                ty: t_name,
            },
            span,
        );
        let struct_decl = arena.alloc_decl(
            Decl::Struct {
                name: s_bar,
                type_params: Vec::new(),
                fields: Vec::new(),
            },
            span,
        );
        let mod_decl = arena.alloc_decl(
            Decl::Import {
                path: vec![s_foo],
                alias: None,
                items: None,
            },
            span,
        );

        let annot = Annot {
            name: s_foreign,
            args: vec![
                AnnotArg {
                    label: Some(s_abi),
                    value: Some(e_abi),
                    span,
                },
                AnnotArg {
                    label: Some(s_iso),
                    value: Some(e_true),
                    span,
                },
                AnnotArg {
                    label: Some(s_other),
                    value: Some(e_num),
                    span,
                },
            ],
            span,
        };
        let sig = build_foreign_sig(&arena, fn_decl, &annot, "foo", &interner);
        assert_eq!(sig.abi, ForeignAbiKind::Gpu);
        assert!(sig.isolated);
        assert_eq!(sig.params, vec!["x: int", "y: _"]);
        assert_eq!(sig.ret, "()");
        assert_eq!(extract_decl_sig_types(&arena, sig_decl, &interner).1, "int");
        assert_eq!(
            extract_decl_sig_types(&arena, struct_decl, &interner).1,
            "struct bar"
        );
        assert_eq!(extract_decl_sig_types(&arena, mod_decl, &interner).1, "()");
    }
}
