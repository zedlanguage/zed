//! Verifier Round-2 surface soundness regressions for `zed_check::witness`
//! covering Defects 1, 3, 4, 5, and 6 (`R3-02a`).

use zed_check::witness::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, KeyMapCheckResult, LambdaCheckInputs,
    UniqueFieldInfo, WitnessContext, check_key_lambda, check_key_map_expr,
    collect_injective_annots,
};
use zed_domains::{
    CatalogEntry, Congruence, EdgeInvertibility, FacetProofGrade, IntDomain, Interval,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::ast::{Decl, ExprId};
use zed_syntax::parse_module;
use zed_types::{FloatDomain, FloatKind, TypeArena, TypeId, TypeNode};

fn run_lambda(
    src: &str,
    fn_name: &str,
    key_ty_fn: impl FnOnce(&mut TypeArena, &mut Interner) -> TypeId,
) -> KeyMapCheckResult {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors on:\n{src}\n{:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let injective_fns =
        collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    let body = find_fn_body(&parsed.arena, &parsed.top_decls, &interner, fn_name);
    let mut arena = TypeArena::new();
    let key_ty = key_ty_fn(&mut arena, &mut interner);
    check_key_lambda(
        LambdaCheckInputs {
            ast: &parsed.arena,
            resolved: &resolved,
            interner: &interner,
            arena: &arena,
            injective_fns,
            unique_fields: FastHashMap::default(),
            source: Some(src),
        },
        body,
        key_ty,
    )
}

fn find_fn_body(
    ast: &zed_syntax::ast::AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
    name: &str,
) -> ExprId {
    for &d in top_decls {
        let mut cur = d;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(cur) {
            cur = *decl;
        }
        if let Some(Decl::Function { name: n, body, .. }) = ast.decl(cur)
            && interner.resolve(*n) == Some(name)
        {
            return *body;
        }
    }
    ExprId(0)
}

fn int_range_ty(arena: &mut TypeArena, lo: i64, hi: i64) -> TypeId {
    let dom = IntDomain::reduce(Interval::from_i64(lo, hi), Congruence::top(), None)
        .unwrap_or_else(IntDomain::top);
    arena.intern(TypeNode::Int(dom))
}

#[test]
fn defect1_float_carrier_never_certified_for_int_arithmetic() {
    let f64_ty = |a: &mut TypeArena, _: &mut Interner| {
        a.intern(TypeNode::Float(FloatDomain::top(FloatKind::F64)))
    };
    assert!(matches!(
        run_lambda("f() = k -> k + 1;", "f", f64_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run_lambda("f() = k -> 2 * k;", "f", f64_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run_lambda("f() = k -> k ^ 3;", "f", f64_ty),
        KeyMapCheckResult::Refused { .. }
    ));
}

#[test]
fn defect3_over_approximated_union_diff_inter_demotes_spurious_collisions() {
    // k : int[0..=1] | int[8..=9], k -> k mod 6 is 100% injective ({0,1,2,3}): MUST NOT emit Collision!
    let r_mod = run_lambda("f() = k -> k mod 6;", "f", |a, _| {
        let lo = int_range_ty(a, 0, 1);
        let hi = int_range_ty(a, 8, 9);
        a.intern(TypeNode::Union(vec![lo, hi].into()))
    });
    assert!(matches!(
        r_mod,
        KeyMapCheckResult::Refused { ref diag, .. } if diag.code.as_str() == E_REMAP_UNPROVED_INJECTIVE
    ));

    // k : int[0..=1] | int[6..=7], k -> k mod 6 genuinely collides at (0, 6) -> MUST keep Collision!
    let r_mod_real = run_lambda("f() = k -> k mod 6;", "f", |a, _| {
        let lo = int_range_ty(a, 0, 1);
        let hi = int_range_ty(a, 6, 7);
        a.intern(TypeNode::Union(vec![lo, hi].into()))
    });
    assert!(matches!(
        r_mod_real,
        KeyMapCheckResult::Collision { ref diag, .. } if diag.code.as_str() == E_REMAP_COLLISION
    ));

    // k : int[-5..=-3] | int[1..=2], k -> k ^ 2 is injective -> candidate (-1, 1) outside type -> Refused!
    let r_pow = run_lambda("f() = k -> k ^ 2;", "f", |a, _| {
        let neg = int_range_ty(a, -5, -3);
        let pos = int_range_ty(a, 1, 2);
        a.intern(TypeNode::Union(vec![neg, pos].into()))
    });
    assert!(matches!(r_pow, KeyMapCheckResult::Refused { .. }));

    // Diff(int[-5..=5], int[-1..=-1]) with k -> k ^ 2: candidate (-1, 1) excluded by Diff -> Refused!
    let r_diff = run_lambda("f() = k -> k ^ 2;", "f", |a, _| {
        let full = int_range_ty(a, -5, 5);
        let excl = int_range_ty(a, -1, -1);
        a.intern(TypeNode::Diff(full, excl))
    });
    assert!(matches!(r_diff, KeyMapCheckResult::Refused { .. }));

    // Inter(int[0..=10], int[0..=4]) with k -> k mod 6: candidate (0, 6) outside Inter -> Refused!
    let r_inter = run_lambda("f() = k -> k mod 6;", "f", |a, _| {
        let wide = int_range_ty(a, 0, 10);
        let tight = int_range_ty(a, 0, 4);
        a.intern(TypeNode::Inter(vec![wide, tight].into()))
    });
    assert!(matches!(r_inter, KeyMapCheckResult::Refused { .. }));

    // Tuple containing an over-approximated Diff coord with genuine constant collision inside exact type.
    let r_tup = run_lambda("f() = k -> 0;", "f", |a, _| {
        let base = int_range_ty(a, 0, 5);
        let excl = int_range_ty(a, 3, 3);
        let diff = a.intern(TypeNode::Diff(base, excl));
        let b = a.intern(TypeNode::Bool);
        let u = a.intern(TypeNode::Unit);
        a.intern(TypeNode::Tuple(vec![diff, b, u].into()))
    });
    assert!(matches!(r_tup, KeyMapCheckResult::Collision { .. }));

    // Diff over opaque Utf8String conservatively demotes candidate OpaqueIdx collision to Refused!
    let r_opaque_diff = run_lambda("f() = k -> 0;", "f", |a, _| {
        let s = a.intern(TypeNode::Utf8String);
        a.intern(TypeNode::Diff(s, s))
    });
    assert!(matches!(r_opaque_diff, KeyMapCheckResult::Refused { .. }));

    // Mixed Union(Never, Tuple([int, int]), Utf8String) with k -> 0 exercises Never/Tuple-mismatch/Opaque
    // exact-inhabitation checks and verifies genuine OpaqueIdx collision on Utf8String.
    let r_mixed_union = run_lambda("f() = k -> 0;", "f", |a, _| {
        let nev = a.intern(TypeNode::Never);
        let i = int_range_ty(a, 0, 5);
        let tup = a.intern(TypeNode::Tuple(vec![i, i].into()));
        let s = a.intern(TypeNode::Utf8String);
        a.intern(TypeNode::Union(vec![nev, tup, s].into()))
    });
    assert!(matches!(r_mixed_union, KeyMapCheckResult::Collision { .. }));

    // Multi-param WitnessContext with (Diff(int[0..=5], {3}), rat) and body `0`:
    // exercises multi-param collision_key_inhabits_params and TypeNode::Rat inhabitation.
    let src_multi = "f(a: int, b: rat) -> int = 0;";
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src_multi, &mut interner);
    assert!(parsed.errors.is_empty());
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let body = find_fn_body(&parsed.arena, &parsed.top_decls, &interner, "f");
    let mut arena = TypeArena::new();
    let base = int_range_ty(&mut arena, 0, 5);
    let excl = int_range_ty(&mut arena, 3, 3);
    let diff_ty = arena.intern(TypeNode::Diff(base, excl));
    let rat_ty = arena.intern(TypeNode::Rat);
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let ctx = WitnessContext {
        ast: &parsed.arena,
        resolved: &resolved,
        interner: &interner,
        arena: &arena,
        key_params: vec![(a_sym, None, diff_ty), (b_sym, None, rat_ty)],
        value_param: None,
        injective_fns: FastHashMap::default(),
        unique_fields: FastHashMap::default(),
    };
    let span = parsed
        .arena
        .expr_span(body)
        .unwrap_or_else(zed_span::Span::synthetic);
    assert!(matches!(
        check_key_map_expr(&ctx, body, span, Some(src_multi)),
        KeyMapCheckResult::Collision { .. }
    ));
}

#[test]
fn defect4_exhaustive_opaque_ast_puns_shadowing_and_backlinked_tier() {
    let src = r#"
@injective
enc(k: int) -> int = k + 1;

op_not() = k -> !k;
op_arr() = k -> [k];
op_rec() = k -> ({ id: k });
op_rec_pun() = k -> ({ k: });
op_method() = k -> k.abs();
op_infix() = k -> k ~add~ 1;
op_safe() = k -> k?.x;
op_facet() = k -> k::len;
op_is() = k -> k is int;
op_range() = k -> k..=10;
op_range_open() = k -> k..;
op_else() = k -> k else #err -> 0;
op_match() = k -> match k { 0 -> 1, x where x > 0 -> x, _ -> 2 };
op_with() = k -> base with { id = k };
op_for() = k -> for x in k where x > 0 { x };
op_nested_lam() = k -> (y = 0) -> y + k;
op_ho_callee() = k -> k(1);
op_pun_tag() = k -> #tag(k:);
op_pun_call() = k -> enc(k:);
op_pun_opaque() = k -> unknown(k:);
op_pun_method() = k -> base.take(k:);
op_lit_const() = k -> "fixed";

widen_method() = (k, v) -> (v.dept(), k);
widen_facet() = (k, v) -> (v::len, k);
widen_rec() = (k, v) -> ({ d: v }, k);
widen_tag() = (k, v) -> (#tag(v), k);
widen_pun_call() = (k, v) -> (unknown(v:), k);
widen_ho_callee() = (k, v) -> (v(1), k);

shadow_if() = k -> { k = 0; if k < 5 { 1 } else { 2 } };
shadow_idx() = k -> { k = 0; k[0] };
shadow_multi_bind() = k -> { k, y = (0, 1); k };
"#;
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let injective_fns =
        collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    let mut arena = TypeArena::new();
    let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));
    let bool_ty = arena.intern(TypeNode::Bool);
    let pair_ty = arena.intern(TypeNode::Tuple(vec![int_ty, int_ty].into()));

    let run = |name: &str, ty| {
        let body = find_fn_body(&parsed.arena, &parsed.top_decls, &interner, name);
        check_key_lambda(
            LambdaCheckInputs {
                ast: &parsed.arena,
                resolved: &resolved,
                interner: &interner,
                arena: &arena,
                injective_fns: injective_fns.clone(),
                unique_fields: FastHashMap::default(),
                source: Some(src),
            },
            body,
            ty,
        )
    };

    // None of these injective/key-dependent opaque forms may emit a false E_REMAP_COLLISION!
    for name in [
        "op_arr",
        "op_rec",
        "op_rec_pun",
        "op_method",
        "op_infix",
        "op_safe",
        "op_facet",
        "op_is",
        "op_range",
        "op_range_open",
        "op_else",
        "op_match",
        "op_with",
        "op_for",
        "op_nested_lam",
        "op_ho_callee",
        "op_pun_opaque",
        "op_pun_method",
    ] {
        assert!(
            matches!(run(name, int_ty), KeyMapCheckResult::Refused { .. }),
            "{name} must return Refused, never false Collision"
        );
    }
    assert!(matches!(
        run("op_not", bool_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("op_pun_tag", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("op_pun_call", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("op_lit_const", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));

    // Every value-dependent widening form MUST classify as WideningResidue + Backlinked!
    for name in [
        "widen_method",
        "widen_facet",
        "widen_rec",
        "widen_tag",
        "widen_pun_call",
        "widen_ho_callee",
    ] {
        assert!(
            matches!(
                run(name, int_ty),
                KeyMapCheckResult::Certified(ref c)
                    if c.witness.entry == CatalogEntry::WideningResidue
                        && c.witness.invertibility == EdgeInvertibility::Backlinked
            ),
            "{name} must be Backlinked WideningResidue"
        );
    }

    // Shadowed key parameters MUST NOT pretend to be Coord(0)!
    assert!(matches!(
        run("shadow_if", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("shadow_idx", pair_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("shadow_multi_bind", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));

    // Shadowed receiver on unique field must NOT certify UniqueField!
    let src_sf = "f() = row -> { row = 0; row.email };";
    let p_sf = parse_module(FileId(0), src_sf, &mut interner);
    let r_sf = resolve_unit(
        &p_sf.arena,
        &p_sf.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let body_sf = find_fn_body(&p_sf.arena, &p_sf.top_decls, &interner, "f");
    let str_ty = arena.intern(TypeNode::Utf8String);
    let email = interner.intern("email");
    let mut uniques = FastHashMap::default();
    uniques.insert(
        (str_ty, email),
        UniqueFieldInfo {
            field: email,
            grade: FacetProofGrade::Proved,
            transactional: false,
        },
    );
    let res_sf = check_key_lambda(
        LambdaCheckInputs {
            ast: &p_sf.arena,
            resolved: &r_sf,
            interner: &interner,
            arena: &arena,
            injective_fns: FastHashMap::default(),
            unique_fields: uniques,
            source: Some(src_sf),
        },
        body_sf,
        str_ty,
    );
    assert!(matches!(res_sf, KeyMapCheckResult::Collision { .. }));
}

#[test]
fn defect5_assume_order_independence_and_defect6_valid_lambda_repairs() {
    // Defect 5: @assume(#injective) MUST stay Assumed regardless of whether @injective is before or after!
    let src_ann = r#"
@assume(#injective)
@injective
a_before_i(x: int) -> int = x;

@injective
@assume(#injective)
i_before_a(x: int) -> int = x;

use_ab() = k -> a_before_i(k);
use_ia() = k -> i_before_a(k);
"#;
    assert!(matches!(
        run_lambda(src_ann, "use_ab", |a, _| a
            .intern(TypeNode::Int(IntDomain::top()))),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run_lambda(src_ann, "use_ia", |a, _| a
            .intern(TypeNode::Int(IntDomain::top()))),
        KeyMapCheckResult::Refused { .. }
    ));

    // Defect 6: non-`k` param lambda `x -> x * 0` produces valid Zed repairs targeting the body!
    let src_rep = "f() = x -> x * 0;";
    let res = run_lambda(src_rep, "f", |a, _| {
        a.intern(TypeNode::Int(IntDomain::top()))
    });
    let KeyMapCheckResult::Collision { diag, .. } = res else {
        assert!(matches!(res, KeyMapCheckResult::Collision { .. }));
        return;
    };
    assert_eq!(diag.repairs.len(), 2);
    let patched_widen = diag.repairs[0].apply(src_rep, FileId(0)).unwrap();
    let patched_reduce = diag.repairs[1].apply(src_rep, FileId(0)).unwrap();
    assert_eq!(patched_widen, "f() = x -> (x * 0, x);");
    assert_eq!(patched_reduce, "f() = x -> (x * 0) >< (+);");

    // Both repaired sources MUST parse with ZERO errors, and Repair 1 MUST re-certify!
    let mut interner = Interner::new();
    assert!(
        parse_module(FileId(0), &patched_widen, &mut interner)
            .errors
            .is_empty()
    );
    assert!(
        parse_module(FileId(0), &patched_reduce, &mut interner)
            .errors
            .is_empty()
    );
    let rechecked = run_lambda(&patched_widen, "f", |a, _| {
        a.intern(TypeNode::Int(IntDomain::top()))
    });
    assert!(matches!(
        rechecked,
        KeyMapCheckResult::Certified(ref c) if c.witness.entry == CatalogEntry::WideningResidue
    ));
}
