//! Coverage closure tests for `zed_check::typed_holes::scan` covering
//! `record_bind_hole_targets`, `record_staged_ret_hole`, `trusted_prelude_start`
//! filtering in `finalize_unrecorded_type_holes`, and all AST type/expr roots.

#![forbid(unsafe_code)]

use zed_check::env::TypeEnv;
use zed_check::typed_holes::{
    E_TYPED_HOLE, finalize_unrecorded_type_holes, record_bind_hole_targets, record_staged_ret_hole,
};
use zed_check::{
    CheckConfig, CheckInputs, check_module_source_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::{BindTarget, Decl};
use zed_syntax::parse_module;

fn check_has_hole(src: &str) {
    let mut interner = Interner::new();
    let (parsed, _resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_TYPED_HOLE),
        "expected E_TYPED_HOLE on:\n{src}\ngot: {:?}",
        typed.diags
    );
}

#[test]
fn typed_holes_direct_api_record_bind_targets_and_staged_ret() {
    let bind_src = "alpha: ? = 42;\n_: ? = 7;\nfn_hole() -> ? = 9;\n";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), bind_src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(bind_src),
    };

    if let Some(Decl::Bind {
        targets,
        ty: Some(tid),
        ..
    }) = parsed.arena.decl(parsed.top_decls[0])
    {
        record_bind_hole_targets(&mut env, &inputs, *tid, int_ty, targets);
        record_bind_hole_targets(&mut env, &inputs, *tid, int_ty, &[]);
    }
    if let Some(Decl::Bind {
        targets,
        ty: Some(tid),
        ..
    }) = parsed.arena.decl(parsed.top_decls[1])
    {
        record_bind_hole_targets(&mut env, &inputs, *tid, int_ty, targets);
    }
    let wild_only = [BindTarget::Wild];
    if let Some(Decl::Bind { ty: Some(tid), .. }) = parsed.arena.decl(parsed.top_decls[0]) {
        record_bind_hole_targets(&mut env, &inputs, *tid, int_ty, &wild_only);
    }

    record_staged_ret_hole(&mut env, &inputs, parsed.top_decls[0], None, int_ty);
    let fn_def = resolved.decl_def(parsed.top_decls[2]);
    assert!(fn_def.is_some());
    record_staged_ret_hole(&mut env, &inputs, parsed.top_decls[2], fn_def, int_ty);
    record_staged_ret_hole(&mut env, &inputs, parsed.top_decls[2], None, int_ty);

    let typed = env.into_typed_unit();
    assert!(typed.typed_holes.iter().any(|h| h.enclosing_fn == "alpha"));
    assert!(
        typed
            .typed_holes
            .iter()
            .any(|h| h.enclosing_fn == "fn_hole")
    );
}

#[test]
fn typed_holes_finalize_respects_trusted_prelude_start_cutoffs() {
    // Case A keeps `f` and skips `g` in `collect_decl_type_roots`.
    // Case B lets `f` enter `ty_stack`, then skips `x: ?` on line 119.
    let prel_src = "f(\n  x: ?\n) -> int = 1;\ng(y: ?) -> int = 2;\n";
    let mut i2 = Interner::new();
    let p2 = parse_module(FileId(0), prel_src, &mut i2);
    let pre2 = standard_prelude_with_collections(&mut i2);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &i2, &pre2);
    let g_start = p2
        .arena
        .decl_span(p2.top_decls[1])
        .map_or(24, |sp| sp.start.0);

    let mut env_a = TypeEnv::new(&r2, &mut i2);
    env_a.intrinsic_config.trusted_prelude_start = Some(g_start);
    {
        let inp2 = CheckInputs {
            ast: &p2.arena,
            resolved: &r2,
            interner: &i2,
            source: Some(prel_src),
        };
        finalize_unrecorded_type_holes(&mut env_a, &inp2, &p2.top_decls);
    }
    let holes_a = env_a.into_typed_unit().typed_holes;
    assert_eq!(holes_a.len(), 1);
    assert_eq!(holes_a[0].enclosing_fn, "f");

    let mut env_b = TypeEnv::new(&r2, &mut i2);
    env_b.intrinsic_config.trusted_prelude_start = Some(4);
    let inp2_b = CheckInputs {
        ast: &p2.arena,
        resolved: &r2,
        interner: &i2,
        source: Some(prel_src),
    };
    finalize_unrecorded_type_holes(&mut env_b, &inp2_b, &p2.top_decls);
    assert!(env_b.into_typed_unit().typed_holes.is_empty());
}

#[test]
fn typed_holes_scan_all_ast_type_constructors() {
    let type_cases = [
        "type TApply = Map(int, ?);\nf() -> int = 1;",
        "type TAtom = #tag(?);\nf() -> int = 1;",
        "type TArr = [?];\nf() -> int = 1;",
        "type TNot = !?;\nf() -> int = 1;",
        "type TRange = ?[0..=5];\nf() -> int = 1;",
        "type TTup = (int, ?);\nf() -> int = 1;",
        "type TAnd = int & ?;\nf() -> int = 1;",
        "type TOr = int | ?;\nf() -> int = 1;",
        "type TRec = { a: ? };\nf() -> int = 1;",
        "type TDiff = (int | #e) \\ ?;\nf() -> int = 1;",
        "type TArrow = (? -> ?);\nf() -> int = 1;",
        "type TDomArrow = int .. ? -> int;\nf() -> int = 1;",
        "type TLeaves = (1, 1.5, 1.5f64, true, \"s\", #a, #_, _, ?);\nf() -> int = 1;",
        "@pure\nf(x: ?) -> int = 1;",
        "_: [?] = [1];\nf() -> int = 1;",
        "struct S { a: ?, b: int = (if 1 is ? { 1 } else { 0 }) }\nf() -> int = 1;",
    ];
    for src in type_cases {
        check_has_hole(src);
    }
}

#[test]
fn typed_holes_scan_all_expr_and_stmt_roots() {
    let expr_cases = [
        "f() -> (int -> bool) = (x: ? = 1) -> x is int;",
        "f(c: bool) -> int = { if c { _ = (1 is ?); }; 0 };",
        "f(x: int) -> int = match x { k where (k is ?) -> k, _ -> 0 };",
        "f(xs: [int]) -> [int] = for x in xs where (x is ?) { x };",
        "f() -> int = loop { initial .k: ? = 0; while k < 1; k' = k + 1; }.k;",
        "f() -> int = loop { initial .k = 0; until (k is ?); k' = k + 1; }.k;",
        "f(x: int) -> bool = !(x is ?);",
        "f(x: int) -> bool = @note (x is ?);",
        "struct R { v: bool }\nf(x: int) -> bool = R(v: x is ?).v;",
        "struct R { v: int }\nf(r: R | #none) = (if 1 is ? { r } else { #none })?.v;",
        "f(xs: [int]) -> bool = (if 1 is ? { xs } else { [] })::nonEmpty;",
        "add_b(a: bool, b: bool) -> bool = a || b;\nf() -> bool = (1 is ?) ~add_b~ false;",
        "f() -> [int] = for x in (if 1 is ? { 0 } else { 1 }) ..< 3 { x };",
        "f(x: int) = x with myFacet(1 is ?);",
        "f(x: int) = (if 1 is ? { x } else { 0 }) without myFacet;",
        "f(x: int) = x without myFacet(1 is ?);",
        "f(xs: [int]) = { ys = xs; ys*.push(if 1 is ? { 1 } else { 0 }) };",
        "f(x: int) -> int = { g(v: ?) -> int = 1; g(x) };",
        "f(x: int) -> (bool, bool) = { return (x is ?, false); };",
        "f(a: bool) -> bool = a &&& (1 is ?);",
        "f() -> { bool } = { 1 is ? };",
        "f() -> { int -> bool } = { 1 -> (1 is ?) };",
        "struct R { a: bool }\nf(r: R) -> R = r with { a = (1 is ?) };",
        "f() -> Utf8String = \"ok=${1 is ?}\";",
        "f(m: { int -> int }) = m as k -> v into (if 1 is ? { k } else { 0 }) -> v;",
        "f(m: { int -> int }) = m as k -> v into k -> v >< (if 1 is ? { (+) } else { (+) });",
        "f(x: int | #e) -> bool = (x is int) else #e -> (1 is ?);",
    ];
    for src in expr_cases {
        check_has_hole(src);
    }
}
