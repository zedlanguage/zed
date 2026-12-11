//! Unit tests covering punned trailing-default arity wrapping and defensive
//! fail-closed guards in [`super`] (`lower_overload_val.rs`).

use zed_intern::Interner;
use zed_resolve::{DefId, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::Param;
use zed_syntax::parse_module;
use zed_zir::{FuncId, RegionKind};

use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer};
use crate::elab::lower_expr_step::ZirLowerer;
use crate::elab::{ElabError, elaborate_unit_checked};
use crate::{check_unit, standard_prelude_with_collections};

use super::{eta_wrap_func, eta_wrap_kfunc, lower_k_trailing_defaults, lower_trailing_defaults};

#[test]
fn punned_trailing_default_function_and_defensive_guards() {
    // End-to-end punned call argument AND punned record field carrying a trailing-default function
    // so `selected_pun_arities` (L61) is exercised through both ZIR and Kernel lowering.
    let src = "\
        f(x: int, y: int = 10) -> int = x + y;\n\
        f(s: Utf8String) -> int = s.len;\n\
        apply(f: (int) -> int) -> int = f(5);\n\
        wrap() -> { f: (int) -> int } = { f: };\n\
        main() -> int = apply(f:) + (wrap().f)(3);\n\
    ";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(!typed.has_errors(), "diags: {:?}", typed.diags.as_slice());
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )
    .expect("elaborate punned default fn");
    assert!(!elab.module.funcs.is_empty());

    // Direct defensive guards on `ZirLowerer` & `KernelLowerer`.
    let sp = Span::synthetic();
    let p_sym = interner.intern("p");
    let g_sym = interner.intern("g");
    let no_def_param = Param {
        name: p_sym,
        ty: None,
        default: None,
        span: sp,
    };
    let mut zctx = ZirLowerer::new(&parsed.arena, &resolved, &typed, &interner);
    let (rid, _) = zctx.create_region(RegionKind::Function, &[]);
    zctx.cur_region = rid;
    // Missing `func_meta` -> `UnresolvedBinding`.
    let err = eta_wrap_func(&mut zctx, DefId(9999), FuncId(0), Some(1), sp).unwrap_err();
    assert!(matches!(err, ElabError::UnresolvedBinding { .. }));

    // Trailing param without default expression -> `UnsupportedExpr`.
    let mut call_args = Vec::new();
    let t_err = lower_trailing_defaults(&mut zctx, &[no_def_param], &mut call_args, sp);
    assert!(matches!(t_err, Some(ElabError::UnsupportedExpr { .. })));

    // KernelLowerer guards: missing `func_infos`, `k >= info.params.len()`, and missing default.
    let mut kctx = KernelLowerer::new(&parsed.arena, &resolved, &typed, &interner);
    let _ = eta_wrap_kfunc(&mut kctx, DefId(9999), Some(1), sp).expect("missing info fallback");
    kctx.func_infos.insert(
        DefId(8888),
        KFuncInfo {
            name: g_sym,
            params: vec![no_def_param],
            is_method: false,
            body: zed_syntax::ast::ExprId(0),
            span: sp,
        },
    );
    let _ = eta_wrap_kfunc(&mut kctx, DefId(8888), Some(1), sp).expect("full arity fallback");
    let mut arg_terms = Vec::new();
    let k_err =
        lower_k_trailing_defaults(&mut kctx, &[no_def_param], &mut arg_terms, sp).unwrap_err();
    assert!(matches!(k_err, ElabError::UnsupportedExpr { .. }));
}
