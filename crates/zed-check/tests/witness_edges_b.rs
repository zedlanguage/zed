//! Edge-case coverage tests (Part B) for `zed_check::witness` (`extract`,
//! `extract_opaque`, `algebra`, and `piecewise_ast`, split cleanly `<= 500 LOC`).

use zed_check::witness::{
    KeyMapCheckResult, LambdaCheckInputs, WitnessContext, check_key_lambda, check_key_map_expr,
    collect_injective_annots,
};
use zed_domains::IntDomain;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

#[test]
fn remaining_witness_extract_algebra_and_piecewise_ast_branches() {
    let src = r#"
@pure
@assume(#other)
plain(x: int) -> int = x;

@injective
type IgnoredAlias = int;

zero_param() = () -> 1;
tup_id() = k -> k;
opaque_field() = k -> k.missing;
bare_atom() = k -> #only;
nested_block() = k -> {
    x = k;
    {
        x = x + 1;
        x
    }
};
no_tail_block() = k -> {
    _ = k;
    x = k;
};
if_non_pw() = k -> if foo(k) { 1 } else { 2 };
if_eq() = k -> if k == 0 { 1 } else { 2 };
if_flipped_ge_and_dead() = k -> if 0 >= k { 2 * k } else if k < -5 { 2 * k } else if 0 < k { 2 * k + 1 } else { 2 * k };
if_flipped_bad_op() = k -> if 0 + k { 1 } else { 2 };
idx_non_name() = k -> (k + 1)[0];
idx_non_tuple() = k -> k[0];
alg_neg_lin() = k -> -(2 * k + 1);
alg_neg_opaque() = k -> -foo(k);
alg_div_mod_pow_bad() = k -> (k div k, k mod k, (k + 1) ^ 2, k ^ 999999999999999999999999999999999999);
alg_mixed_rat_int() = k -> (2 * k + 1) + 0.5r;
alg_rat_cancel() = k -> (k * 2r - k * 2r) + 1r;
alg_int_zero_scale_const() = k -> 2 * (k - k);
alg_rat_scale_const() = k -> 0.5r * 4r;
alg_opaque_merges() = k -> -(2 * k + (k mod 3)) + (-(if k < 0 { k } else { k + 1 })) + ((k, k) + 1) + ((k * 1.5r) * (k * 1.5r));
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
    let annots = collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    assert!(annots.is_empty());

    let mut arena = TypeArena::new();
    let int_ty = arena.intern(TypeNode::Int(IntDomain::top()));
    let rat_ty = arena.intern(TypeNode::Rat);
    let pair_ty = arena.intern(TypeNode::Tuple(vec![int_ty, int_ty].into()));

    let run = |name: &str, ty| {
        let body = parsed
            .top_decls
            .iter()
            .find_map(|&d| match parsed.arena.decl(d) {
                Some(Decl::Function { name: n, body, .. })
                    if interner.resolve(*n) == Some(name) =>
                {
                    Some(*body)
                }
                _ => None,
            })
            .unwrap();
        check_key_lambda(
            LambdaCheckInputs {
                ast: &parsed.arena,
                resolved: &resolved,
                interner: &interner,
                arena: &arena,
                injective_fns: FastHashMap::default(),
                unique_fields: FastHashMap::default(),
                source: Some(src),
            },
            body,
            ty,
        )
    };

    assert!(matches!(
        run("zero_param", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("tup_id", pair_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("opaque_field", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("bare_atom", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("nested_block", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("no_tail_block", pair_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("if_non_pw", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("if_eq", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("if_flipped_ge_and_dead", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("if_flipped_bad_op", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("idx_non_name", pair_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("idx_non_tuple", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("alg_neg_lin", int_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("alg_neg_opaque", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("alg_div_mod_pow_bad", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));
    assert!(matches!(
        run("alg_mixed_rat_int", rat_ty),
        KeyMapCheckResult::Certified(_)
    ));
    assert!(matches!(
        run("alg_rat_cancel", rat_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("alg_int_zero_scale_const", int_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("alg_rat_scale_const", rat_ty),
        KeyMapCheckResult::Collision { .. }
    ));
    assert!(matches!(
        run("alg_opaque_merges", int_ty),
        KeyMapCheckResult::Refused { .. }
    ));

    let src_mm = "f(a: int, b: int) = if a < 0 { a } else if b < 0 { b } else { a };";
    let p_mm = parse_module(FileId(0), src_mm, &mut interner);
    let r_mm = resolve_unit(
        &p_mm.arena,
        &p_mm.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    assert!(matches!(
        p_mm.arena.decl(p_mm.top_decls[0]),
        Some(Decl::Function { .. })
    ));
    if let Some(Decl::Function { params, body, .. }) = p_mm.arena.decl(p_mm.top_decls[0]) {
        let ctx_mm = WitnessContext {
            ast: &p_mm.arena,
            resolved: &r_mm,
            interner: &interner,
            arena: &arena,
            key_params: vec![
                (params[0].name, None, int_ty),
                (params[1].name, None, int_ty),
            ],
            value_param: None,
            injective_fns: FastHashMap::default(),
            unique_fields: FastHashMap::default(),
        };
        assert!(matches!(
            check_key_map_expr(&ctx_mm, *body, Span::synthetic(), None),
            KeyMapCheckResult::Refused { .. }
        ));
    }
}
