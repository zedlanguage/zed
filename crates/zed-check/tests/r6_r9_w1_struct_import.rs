//! `R6-R9-U5` & `R6-R9-U6` regression tests for memoized `struct_import`
//! flattening, single-emission missing/cyclic import diagnostics, and `#1077`
//! single-site revert kills (`record.rs:90`, `record.rs:98`, and
//! `struct_import/raw.rs:288` `W13` directly inside `zed-check`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::diag::E_UNKNOWN_TYPE;
use zed_check::erased::check_unit_erased;
use zed_check::obligations::{
    CheckBuildPolicy, check_unit_obligations, semantic_ast_digest_erasing_call_location,
};
use zed_check::taint::{TaintConfig, analyze_unit_taint_with_config};
use zed_check::{
    CheckConfig, CheckInputs, StructInfo, TypeEnv, TypedUnit, check_module_source_with_config,
    lower_all_structs, lower_type, register_struct_decl, resolve_named_receiver_ty,
    standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, Stmt};
use zed_syntax::{ParseOutput, SyntaxMode, parse_module_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> (ParseOutput, ResolvedUnit, TypedUnit, Interner) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    (parsed, resolved, typed, interner)
}

fn find_top_struct<'a>(
    parsed: &ParseOutput,
    resolved: &ResolvedUnit,
    typed: &'a TypedUnit,
    interner: &Interner,
    target: &str,
) -> Result<(DeclId, DefId, &'a StructInfo), Box<dyn Error>> {
    for &(mut decl_id) in &parsed.top_decls {
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(decl_id) {
            decl_id = *decl;
        }
        if let Some(Decl::Struct { name, .. }) = parsed.arena.decl(decl_id)
            && interner.resolve(*name) == Some(target)
        {
            let def_id = resolved
                .decl_def(decl_id)
                .ok_or_else(|| format!("missing DefId for struct `{target}`"))?;
            let info = typed
                .struct_info(def_id)
                .ok_or_else(|| format!("missing StructInfo for `{target}`"))?;
            return Ok((decl_id, def_id, info));
        }
    }
    Err(format!("top-level struct `{target}` not found").into())
}

fn field_names<'a>(info: &StructInfo, interner: &'a Interner) -> Vec<&'a str> {
    info.fields
        .iter()
        .filter_map(|f| interner.resolve(f.name))
        .collect()
}

fn field_default_int<'a>(
    ast: &AstArena,
    info: &StructInfo,
    interner: &'a Interner,
    field: &str,
) -> Option<&'a str> {
    let f = info
        .fields
        .iter()
        .find(|f| interner.resolve(f.name) == Some(field))?;
    let expr_id = f.default?;
    match ast.expr(expr_id) {
        Some(Expr::Int(sym)) => interner.resolve(*sym),
        _ => None,
    }
}

fn collect_local_type_aliases(
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
) -> Vec<(String, DeclId, zed_syntax::ast::TypeId)> {
    let mut found = Vec::new();
    for &did in top_decls {
        let Some(Decl::Function { body, .. }) = ast.decl(did) else {
            continue;
        };
        let Some(Expr::Block { stmts, .. }) = ast.expr(*body) else {
            continue;
        };
        for &sid in stmts {
            let Some(Stmt::Decl(inner_id)) = ast.stmt(sid) else {
                continue;
            };
            if let Some(Decl::TypeAlias { name, ty, .. }) = ast.decl(*inner_id)
                && let Some(s) = interner.resolve(*name)
            {
                found.push((s.to_owned(), *inner_id, *ty));
            }
        }
    }
    found
}

fn assert_single_unknown_on_decl(tag: &str, src: &str, decl_idx: usize) -> TestRes {
    let (parsed, _resolved, typed, _interner) = check_src(src);
    let owner_span = parsed
        .arena
        .decl_span(parsed.top_decls[decl_idx])
        .ok_or_else(|| format!("missing span for declaring struct in `{tag}`"))?;
    let unknowns: Vec<_> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_UNKNOWN_TYPE && d.headline.contains("unknown imported struct"))
        .collect();
    assert_eq!(
        unknowns.len(),
        1,
        "{tag}: must emit unknown imported struct once, got: {unknowns:?}"
    );
    let dspan = unknowns[0].labels[0].span;
    assert!(
        dspan.start >= owner_span.start && dspan.end <= owner_span.end,
        "{tag}: diagnostic must be on declaring struct ({owner_span:?}), got {dspan:?}"
    );
    Ok(())
}

#[test]
fn r6_r9_u5_unknown_import_chain_single_emission() -> TestRes {
    let fwd = "struct A { import Unknown }
struct B { import A }
struct C { import B }
";
    assert_single_unknown_on_decl("forward_chain", fwd, 0)?;

    let rev = "struct C { import B }
struct B { import A }
struct A { import Unknown }
";
    assert_single_unknown_on_decl("reverse_chain", rev, 2)?;

    let multi = "struct A { import Unknown }
struct B { import A }
struct D { import Unknown }
struct E { import D }
struct Q { import Foo.Bar }
struct Q2 { import Q }
";
    let (_pm, _rm, t_multi, _im) = check_src(multi);
    let multi_unknowns: Vec<_> = t_multi
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_UNKNOWN_TYPE && d.headline.contains("unknown imported struct"))
        .collect();
    assert_eq!(
        multi_unknowns.len(),
        3,
        "expected exactly 3 unknown-import diagnostics (A, D, Q), got: {multi_unknowns:?}"
    );
    Ok(())
}
#[test]
fn r6_r9_u5_cycles_and_cyclic_diamonds_never_corrupt_memo_cache() -> TestRes {
    let src = "\
struct Base { b0: int = 1 }
struct CycA { import CycB, import Base, a: int = 2 }
struct CycB { import CycA, b: int = 3 }
struct UseA { import CycA }
struct UseB { import CycB }
struct CycMid1 { import CycA }
struct CycMid2 { import CycB }
struct CycOuter { import CycMid1, import CycMid2 }
struct CycDiam { import CycA, import CycB }
struct SelfCyc { import SelfCyc, s: int = 4 }
struct AcycAfter { import Base, ok: int = 5 }
";
    let (parsed, resolved, typed, interner) = check_src(src);
    let cycle_diags: Vec<_> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_UNKNOWN_TYPE && d.headline.contains("cyclic"))
        .collect();
    assert_eq!(
        cycle_diags.len(),
        3,
        "each cyclic import site (CycA, CycB, SelfCyc) must emit once, got: {cycle_diags:?}"
    );

    let (_, _, info_a) = find_top_struct(&parsed, &resolved, &typed, &interner, "CycA")?;
    let (_, _, info_b) = find_top_struct(&parsed, &resolved, &typed, &interner, "CycB")?;
    let (_, _, info_self) = find_top_struct(&parsed, &resolved, &typed, &interner, "SelfCyc")?;
    let (_, _, info_ok) = find_top_struct(&parsed, &resolved, &typed, &interner, "AcycAfter")?;
    assert_eq!(field_names(info_a, &interner), vec!["b", "b0", "a"]);
    assert_eq!(field_names(info_b, &interner), vec!["b0", "a", "b"]);
    assert_eq!(field_names(info_self, &interner), vec!["s"]);
    assert_eq!(field_names(info_ok, &interner), vec!["b0", "ok"]);

    let _er = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    let _ob = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        None,
        CheckBuildPolicy::default(),
    );
    let _dg =
        semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner);
    let _ta = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &TaintConfig::standard(),
    );
    Ok(())
}

#[test]
fn r6_r9_u5_memoized_chains_forward_reverse_dup_and_five_passes() -> TestRes {
    let mut src = String::from("struct S0 { f: int = 42 }\n");
    for i in 1..32 {
        let _ = writeln!(src, "struct S{i} {{ import S{} }}", i - 1);
    }
    for i in (1..32).rev() {
        let _ = writeln!(src, "struct R{i} {{ import R{} }}", i - 1);
    }
    src.push_str(
        "struct R0 { f: int = 42 }\n\
         struct DupBefore { import LaterBase, import LaterBase }\n\
         struct LaterBase { f: int = 42 }\n\
         struct Dup { import S0, import S0 }\n\
         local_shadow() -> int = {\n\
           struct S0 { f: int = 99 }\n\
           struct Sub { import S0 }\n\
           Sub().f\n\
         };\n\
         main() -> int = S31().f + R31().f + Dup().f + local_shadow();\n",
    );
    let (parsed, resolved, typed, interner) = check_src(&src);
    assert!(
        typed.diags.as_slice().is_empty(),
        "unexpected type diagnostics: {:?}",
        typed.diags.as_slice()
    );
    for name in ["S31", "R31", "Dup", "DupBefore"] {
        let (_, _, info) = find_top_struct(&parsed, &resolved, &typed, &interner, name)?;
        assert_eq!(field_names(info, &interner), vec!["f"]);
        assert_eq!(
            field_default_int(&parsed.arena, info, &interner, "f"),
            Some("42")
        );
    }
    let er = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert!(er.refusals.is_empty(), "erased refusals: {:?}", er.refusals);
    let ob = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        None,
        CheckBuildPolicy::default(),
    );
    assert!(
        ob.diagnostics.is_empty(),
        "obligation diags: {:?}",
        ob.diagnostics
    );
    let d1 = semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner);
    let d2 = semantic_ast_digest_erasing_call_location(&parsed.arena, &parsed.top_decls, &interner);
    assert_eq!(d1, d2);
    let ta = analyze_unit_taint_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        Some(&typed.selected_calls),
        &typed.effects,
        &interner,
        &TaintConfig::standard(),
    );
    assert!(
        ta.diags.as_slice().is_empty(),
        "taint diags: {:?}",
        ta.diags.as_slice()
    );
    Ok(())
}

#[test]
fn r6_r9_u6_1077_kills_record_line_90_struct_by_name_check() -> TestRes {
    // 1. Private block-local struct in `fn_a` must NEVER leak into `env.struct_by_name`
    //    where a sibling function `fn_b` could silently `import InnerOnly`.
    let leak_import_src = "\
fn_a() -> int = {
    struct InnerOnly { secret: int = 7 }
    InnerOnly().secret
};
fn_b() -> int = {
    struct BadSub { import InnerOnly, y: int = 1 }
    BadSub().y
};
";
    let (_p1, _r1, t1, _i1) = check_src(leak_import_src);
    let has_unknown_inner = t1
        .diags
        .as_slice()
        .iter()
        .any(|d| d.code == E_UNKNOWN_TYPE && d.headline.contains("InnerOnly"));
    assert!(
        has_unknown_inner,
        "record.rs:90 check failed: block-local `InnerOnly` leaked into `env.struct_by_name`: {:?}",
        t1.diags.as_slice()
    );

    // 2. Block-local `struct S { b: int }` must NEVER overwrite top-level `struct S { a: int }`
    //    in `env.struct_by_name` used by subsequent top-level method `S.get_a`.
    let shadow_method_src = "\
struct S { a: int = 10 }
fn_a() -> int = {
    struct S { b: int = 20 }
    S().b
};
S.get_a() -> int = this.a;
main() -> int = S().get_a() + fn_a();
";
    let (_p2, _r2, t2, _i2) = check_src(shadow_method_src);
    assert!(
        t2.diags.as_slice().is_empty(),
        "record.rs:90 check failed: block-local `struct S` overwrote top-level `S` for `S.get_a`: {:?}",
        t2.diags.as_slice()
    );

    // 3. `Pat::Ctor` after a private block-local struct `InnerPat` must NOT resolve it via
    //    `env.struct_by_name` (and must reject an unknown field only on genuine structs).
    let pat_leak_src = "\
fn_a() -> int = {
    struct InnerPat { x: int = 7 }
    InnerPat().x
};
fn_b(v: { x: int }) -> int = match v {
    InnerPat(bogus: 1) -> 1,
    _ -> 0,
};
";
    let (p3, r3, _t3, mut i3) = check_src(pat_leak_src);
    let inner_pat_sym = i3.intern("InnerPat");
    let mut env = TypeEnv::new(&r3, &mut i3);
    let inputs = CheckInputs {
        ast: &p3.arena,
        resolved: &r3,
        interner: &i3,
        source: Some(pat_leak_src),
    };
    // Locate the block-local `struct InnerPat` DeclId and pass it directly to `register_struct_decl`.
    if let Some(Decl::Function { body, .. }) = p3.arena.decl(p3.top_decls[0])
        && let Some(Expr::Block { stmts, .. }) = p3.arena.expr(*body)
        && let Some(Stmt::Decl(local_struct_decl)) = p3.arena.stmt(stmts[0])
    {
        register_struct_decl(&mut env, &inputs, *local_struct_decl);
    }
    assert!(
        !env.struct_by_name.contains_key(&inner_pat_sym),
        "record.rs:90 check failed: `register_struct_decl` inserted block-local struct into `env.struct_by_name`"
    );
    Ok(())
}

fn register_and_lower_local_aliases(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[DeclId],
    top_recv_ty: zed_types::TypeId,
) -> TestRes {
    let local_aliases = collect_local_type_aliases(inputs.ast, top_decls, inputs.interner);
    assert_eq!(local_aliases.len(), 2, "expected local T and InnerAlias");
    for (name, decl_id, ast_ty) in local_aliases {
        let local_def = inputs
            .resolved
            .decl_def(decl_id)
            .ok_or_else(|| format!("missing DefId for local alias `{name}`"))?;
        register_struct_decl(env, inputs, decl_id);
        let lowered = lower_type(env, inputs.ast, inputs.resolved, inputs.interner, ast_ty);
        env.lowered_aliases.insert(local_def, lowered);
        assert!(env.type_aliases.contains_key(&local_def));
        if name == "T" {
            assert_ne!(lowered, top_recv_ty);
        }
    }
    Ok(())
}

#[test]
fn r6_r9_u6_1077_kills_record_line_98_type_alias_by_name_check() -> TestRes {
    let src = "\
type T = { a: int };
fn_a() -> int = {
    type T = { b: int };
    type InnerAlias = { c: int };
    local x: T = { b: 1 };
    local y: InnerAlias = { c: 2 };
    x.b + y.c
};
T.get_a() -> int = this.a;
main() -> int = { a: 5 }.get_a() + fn_a();
";
    let (_p0, _r0, t0, _i0) = check_src(src);
    assert!(
        t0.diags.as_slice().is_empty(),
        "expected clean end-to-end check, got: {:?}",
        t0.diags.as_slice()
    );

    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::Legacy);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let sym_t = interner.intern("T");
    let sym_inner = interner.intern("InnerAlias");
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let inputs = CheckInputs {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        source: Some(src),
    };

    let top_t_def = resolved
        .decl_def(parsed.top_decls[0])
        .ok_or("missing DefId for top-level type alias T")?;
    register_struct_decl(&mut env, &inputs, parsed.top_decls[0]);
    lower_all_structs(&mut env, &inputs, &parsed.top_decls);
    assert_eq!(env.type_alias_by_name.get(&sym_t), Some(&top_t_def));
    let top_recv_ty = resolve_named_receiver_ty(&mut env, &inputs, sym_t);
    assert_ne!(top_recv_ty, env.arena.any);

    register_and_lower_local_aliases(&mut env, &inputs, &parsed.top_decls, top_recv_ty)?;
    assert_eq!(
        env.type_alias_by_name.get(&sym_t),
        Some(&top_t_def),
        "record.rs:98 check failed: block-local `type T` overwrote top-level `type_alias_by_name`"
    );
    assert!(
        !env.type_alias_by_name.contains_key(&sym_inner),
        "record.rs:98 check failed: block-local `InnerAlias` leaked into `type_alias_by_name`"
    );
    assert_eq!(
        resolve_named_receiver_ty(&mut env, &inputs, sym_t),
        top_recv_ty,
        "record.rs:98 check failed: top-level receiver `T` resolved to local alias"
    );
    assert_eq!(
        resolve_named_receiver_ty(&mut env, &inputs, sym_inner),
        env.arena.any,
        "record.rs:98 check failed: block-local `InnerAlias` resolved as top-level receiver"
    );
    Ok(())
}

#[test]
fn r6_r9_u6_1077_kills_w13_diamond_first_import_wins_in_zed_check() -> TestRes {
    let src = "\
struct L { v: int = 1, l_only: int = 10 }
struct R { v: int = 2, r_only: int = 20 }
struct NoDef { v: int }
struct MidLR { import L, import R }
struct SubLR { import MidLR }
struct MidRL { import R, import L }
struct SubRL { import MidRL }
struct MidFallback { import NoDef, import R }
struct SubFallback { import MidFallback }
struct MidOverride { import L, v: int = 99 }
struct SubOverride { import MidOverride }
main() -> int = SubLR().v + SubRL().v + SubFallback().v + SubOverride().v;
";
    let (parsed, resolved, typed, interner) = check_src(src);
    assert!(
        typed.diags.as_slice().is_empty(),
        "W13 fixture must type-check cleanly, got: {:?}",
        typed.diags.as_slice()
    );

    let (_, _, mid_lr) = find_top_struct(&parsed, &resolved, &typed, &interner, "MidLR")?;
    let (_, _, sub_lr) = find_top_struct(&parsed, &resolved, &typed, &interner, "SubLR")?;
    let (_, _, mid_rl) = find_top_struct(&parsed, &resolved, &typed, &interner, "MidRL")?;
    let (_, _, sub_rl) = find_top_struct(&parsed, &resolved, &typed, &interner, "SubRL")?;
    let (_, _, sub_fb) = find_top_struct(&parsed, &resolved, &typed, &interner, "SubFallback")?;
    let (_, _, sub_ov) = find_top_struct(&parsed, &resolved, &typed, &interner, "SubOverride")?;

    // Flattened field order directly inside `zed-check`.
    assert_eq!(
        field_names(mid_lr, &interner),
        vec!["v", "l_only", "r_only"]
    );
    assert_eq!(
        field_names(sub_lr, &interner),
        vec!["v", "l_only", "r_only"]
    );
    assert_eq!(
        field_names(mid_rl, &interner),
        vec!["v", "r_only", "l_only"]
    );
    assert_eq!(
        field_names(sub_rl, &interner),
        vec!["v", "r_only", "l_only"]
    );

    // W13 (`struct_import/raw.rs:288`): first-import-wins, missing-default fallback, own override.
    for (label, info, want) in [
        ("MidLR.v", mid_lr, "1"),
        ("SubLR.v", sub_lr, "1"),
        ("MidRL.v", mid_rl, "2"),
        ("SubRL.v", sub_rl, "2"),
        ("SubFallback.v", sub_fb, "2"),
        ("SubOverride.v", sub_ov, "99"),
    ] {
        assert_eq!(
            field_default_int(&parsed.arena, info, &interner, "v"),
            Some(want),
            "W13: {label} expected default `{want}`"
        );
    }
    assert!(!sub_lr.fields[0].alias_spans.is_empty());
    assert!(!sub_ov.fields[0].alias_spans.is_empty());
    Ok(())
}
