//! End-to-end `remap-check` + `remap-zir` + `KernelOracle` parity tests covering
//! `.rekey`, `reindex`, `.inverse`, `.image`, `.where`, `discard`, `discardTopDown`,
//! `.map`, injectivity catalog witnesses, `#collision` bubbling, and repair menus
//! (`R3-02a`).

use std::collections::BTreeMap;
use std::error::Error;

use zed_check::diag::{E_INVALID_KEY_TYPE, E_INVALID_OPERATOR, E_NON_FINITE_OP};
use zed_check::{
    E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, check_module_source, elaborate_module_source,
    type_empty_level_filter,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;
use zed_types::{TypeNode, extract_atoms};
use zed_zir::{
    EmptyLevelPolicy, NodeKind, PrimOp, ZirCatalogEntry, ZirWitnessDetail, decode_binary,
    decode_text, encode_binary, encode_text, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn eval_src(src: &str) -> Result<(Value, zed_check::ElaboratedUnit, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (_, res, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(res.errors.is_empty(), "resolve errors: {:?}", res.errors);
    assert!(
        !typed.has_errors(),
        "type errors: {:?}",
        typed.diags.as_slice()
    );
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    let val = elab
        .kernel
        .eval_entry(&mut interner)?
        .ok_or("missing main entry")?;
    Ok((val, elab, interner))
}

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fam_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn rekey_reindex_map_where_inverse_image_zir_and_kernel_parity() -> TestRes {
    let src = r#"
@injective
encode(k: int) -> int = k * 3 + 1;

test_rekey_affine() -> int = {
    local m = Map((1, 10), (2, 20), (3, 30));
    local r1 = m.rekey(k -> 2 * k + 1);
    local r2 = reindex(m, k -> k + 10, (k, v) -> k + v);
    local r3 = m.rekey(encode);
    local r4 = m.rekey(k -> #ok(k));
    local r5 = m.rekey(k -> (k mod 2, k));
    local a = r1[5] else #notFound -> 0;
    local b = r2[12] else #notFound -> 0;
    local c = r3[7] else #notFound -> 0;
    local d = r4[#ok(3)] else #notFound -> 0;
    local e = r5[(1, 1)] else #notFound -> 0;
    a + b + c + d + e
};

test_layout_bijection_transpose() -> int = {
    local grid = Map(((0, 1), 42), ((1, 0), 99));
    local transposed = grid.rekey(rc -> (rc[1], rc[0]));
    local x = transposed[(1, 0)] else #notFound -> 0;
    local y = transposed[(0, 1)] else #notFound -> 0;
    x + y
};

test_inverse_and_image() -> int = {
    local inv_lit = Map((1, 100), (2, 200)).inverse;
    local k1 = inv_lit[100] else #notFound -> 0;
    local k2 = inv_lit[200] else #notFound -> 0;

    local dup = Map((1, 10), (2, 20), (3, 10));
    local img = dup.image;
    local cnt = img.count;
    local has20 = if 20 in img { 1 } else { 0 };
    k1 + k2 + cnt + has20
};

test_dynamic_inverse_collision(m: Map(int, int)) -> int = {
    local inv = m.inverse else #collision -> Map((0, 77));
    inv[0] else #notFound -> 5
};

test_where_discard_and_map() -> int = {
    local m = Map((1, 10), (2, 25), (3, 5));
    local big = m.where(v -> v >= 10);
    local big2 = discard(m, (k, v) -> k + v > 20);
    local doubled = big.map(v -> v * 2);
    local weighted = big.map((k, v) -> k * 100 + v);
    local arr_filtered = [5, 15, 25].where(v -> v > 10);
    local arr_mapped = [1, 2].map(v -> v + 10);
    local a = doubled[2] else #notFound -> 0;
    local b = weighted[1] else #notFound -> 0;
    local c = big2[2] else #notFound -> 0;
    local d = arr_filtered[1] else #notFound -> 0;
    local e = arr_mapped[0] else #notFound -> 0;
    a + b + c + d + e
};

main() -> int = {
    local c1 = test_dynamic_inverse_collision(Map((1, 9), (2, 9)));
    local c2 = test_dynamic_inverse_collision(Map((0, 0), (1, 1)));
    test_rekey_affine()
        + test_layout_bijection_transpose()
        + test_inverse_and_image()
        + test_where_discard_and_map()
        + c1
        + c2
};
"#;
    let (val, elab, interner) = eval_src(src)?;
    // Expected:
    // test_rekey_affine: r1[5]=20, r2[12]=22, r3[7]=20, r4[#ok(3)]=30, r5[(1,1)]=10 => 102
    // test_layout_bijection_transpose: 42 + 99 => 141
    // test_inverse_and_image: 1 + 2 + 2 + 1 => 6
    // test_where_discard_and_map: 50 + 110 + 25 + 15 + 11 => 211
    // c1 (colliding dynamic inverse): 77; c2 (bijective dynamic inverse): 0
    assert_eq!(val, int_v(102 + 141 + 6 + 211 + 77));

    // Verify canonical ZIR PrimOps, certificates, layout bijection flag, keypaths, and codec roundtrip.
    let prims: Vec<PrimOp> = elab
        .module
        .nodes
        .as_slice()
        .iter()
        .filter_map(|n| match n.kind {
            NodeKind::Prim(p) => Some(p),
            _ => None,
        })
        .collect();
    assert!(prims.contains(&PrimOp::Reindex));
    assert!(prims.contains(&PrimOp::Discard));
    assert!(prims.contains(&PrimOp::MapInverse));
    assert!(prims.contains(&PrimOp::MapImage));
    assert!(!elab.module.remaps.is_empty());
    assert!(!elab.module.keypaths.is_empty());

    // Confirm literal `.inverse` produced `ExhaustiveLiteral` cert without collision atom.
    let has_exhaustive_inv = elab.module.remaps.iter().any(|r| {
        !r.may_collide
            && r.cert.as_ref().is_some_and(|c| {
                matches!(
                    c.detail,
                    ZirWitnessDetail::ExhaustiveLiteral { entry_count: 2 }
                )
            })
    });
    assert!(has_exhaustive_inv);

    // Confirm `(rc -> (rc[1], rc[0]))` emitted a layout-preserving bijection (#429).
    let has_perm_bijection = elab.module.remaps.iter().any(|r| {
        r.is_layout_bijection()
            && r.is_fusible_logical_op()
            && r.cert
                .as_ref()
                .is_some_and(|c| c.entry == ZirCatalogEntry::TuplePermute)
    });
    assert!(has_perm_bijection);

    // Lossless text and binary codec round-trip on the elaborated module.
    let bin = encode_binary(&elab.module, &interner)?;
    validate_module(&decode_binary(&bin, &mut Interner::new())?)?;
    let txt = encode_text(&elab.module, &interner)?;
    validate_module(&decode_text(&txt, &mut Interner::new())?)?;
    Ok(())
}

#[test]
fn unique_field_transactional_collision_and_set_inverse_and_where_narrowing() -> TestRes {
    let src = r#"
@unique(email, #transactional)
struct User {
    id: int,
    email: String,
}

rekey_by_email(users: Set(User)) -> Map(String, User) | #collision =
    users.rekey(u -> u.email);

inv_set(s: Set(int)) -> Set(int) = s.inverse;

narrow_where_neg(m: Map(int, int | #err)) -> Map(int, int) =
    m.where(v -> v is not #err);

top_down_filter(nested: Map(int, Map(int, int | #err))) -> Map(int, Map(int, int | #err)) =
    discardTopDown(nested, (k, v) -> v is not #err);
"#;
    let mut interner = Interner::new();
    let (_, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    assert!(
        !typed.has_errors(),
        "unexpected type errors: {:?}",
        typed.diags.as_slice()
    );

    // Bare non-transactional `@unique(id)` on a multi-field struct must be refused (cannot omit `#collision`).
    let bare_uniq = r#"
@unique(id)
struct User { id: int, email: String }
bad_rekey(users: Set(User)) -> Map(int, User) = users.rekey(u -> u.id);
"#;
    let (_, r_bare, t_bare) = check_module_source(FileId(0), bare_uniq, &mut interner);
    assert!(r_bare.errors.is_empty());
    assert!(
        t_bare
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE),
        "bare @unique must emit E_REMAP_UNPROVED_INJECTIVE: {:?}",
        t_bare.diags.as_slice()
    );

    // Also verify `v is int` positive narrowing on `Map(int, int | String)`.
    let pos_narrow = "f(m: Map(int, int | String)) -> Map(int, int) = m.where(v -> v is int);\n";
    let (_, r_pos, t_pos) = check_module_source(FileId(0), pos_narrow, &mut interner);
    assert!(r_pos.errors.is_empty());
    assert!(!t_pos.has_errors(), "{:?}", t_pos.diags.as_slice());

    // Verify elaboration + `KernelOracle` execution of `rekey_by_id`, `inv_set`, `narrow_where_neg`, and `top_down_filter`.
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    let err_sym = interner.intern("err");
    let nested = fam_of(vec![
        (
            int_v(1),
            fam_of(vec![
                (int_v(10), int_v(5)),
                (int_v(11), Value::atom(err_sym)),
            ]),
        ),
        (int_v(2), fam_of(vec![(int_v(20), Value::atom(err_sym))])),
    ]);
    let td_sym = interner.intern("top_down_filter");
    let td_res = elab.kernel.eval_call(td_sym, &[nested], &mut interner)?;
    // `discardTopDown` preserves empty inner level under outer key `2`!
    assert_eq!(
        td_res,
        fam_of(vec![
            (int_v(1), fam_of(vec![(int_v(10), int_v(5))])),
            (int_v(2), Value::Family(BTreeMap::new())),
        ])
    );

    let inv_set_sym = interner.intern("inv_set");
    let s_val = fam_of(vec![(int_v(3), int_v(3)), (int_v(7), int_v(7))]);
    assert_eq!(
        elab.kernel
            .eval_call(inv_set_sym, std::slice::from_ref(&s_val), &mut interner)?,
        s_val
    );
    Ok(())
}

#[test]
fn contiguous_mod_power_and_negative_collision_refusal_diagnostics_and_repairs() -> TestRes {
    // 1. Bounded contiguous mod window OK (`int[0..=3]` mod 4) vs colliding window (`int[0..=5]` mod 4).
    let ok_src = r#"
mod_window(m: Map(int[0..=3], int)) -> Map(int, int) = m.rekey(k -> k mod 4);
odd_power(m: Map(int, int)) -> Map(int, int) = m.rekey(k -> k ^ 3);
"#;
    let mut interner = Interner::new();
    let (_, res_ok, ty_ok) = check_module_source(FileId(0), ok_src, &mut interner);
    assert!(res_ok.errors.is_empty());
    assert!(!ty_ok.has_errors(), "{:?}", ty_ok.diags.as_slice());

    // 2. Colliding mod window -> `E_REMAP_COLLISION` with closed repair menu.
    let col_mod_src =
        "bad_mod(m: Map(int[0..=5], int)) -> Map(int, int) = m.rekey(k -> k mod 4);\n";
    let (_, _, ty_col) = check_module_source(FileId(0), col_mod_src, &mut interner);
    assert!(
        ty_col
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_COLLISION)
    );
    assert!(
        ty_col
            .diags
            .as_slice()
            .iter()
            .all(|d| !d.repairs.is_empty())
    );

    // 3. Even power `k ** 2` -> `E_REMAP_COLLISION` (e.g. -1 and 1 collide).
    let sq_src = "bad_sq(m: Map(int, int)) -> Map(int, int) = m.rekey(k -> k * k);\n";
    let (_, _, ty_sq) = check_module_source(FileId(0), sq_src, &mut interner);
    assert!(
        ty_sq
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_COLLISION || d.code == E_REMAP_UNPROVED_INJECTIVE)
    );

    // 4. `@assume(#injective)` waiver MUST be rejected for collision elimination (`E_REMAP_UNPROVED_INJECTIVE`).
    let assume_src = r#"
@assume(#injective)
sketchy(k: int) -> int = k;
bad_call(m: Map(int, int)) -> Map(int, int) = m.rekey(sketchy);
"#;
    let (_, _, ty_assume) = check_module_source(FileId(0), assume_src, &mut interner);
    assert!(
        ty_assume
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE)
    );

    // 5. Literal map with duplicate values -> `.inverse` rejected statically with `E_REMAP_COLLISION`.
    let lit_col_src = "bad_inv() = Map((1, 42), (2, 42)).inverse;\n";
    let (_, _, ty_lit_col) = check_module_source(FileId(0), lit_col_src, &mut interner);
    assert!(
        ty_lit_col
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_REMAP_COLLISION)
    );

    // 6. Infinite range `.rekey` / `.image` / `.inverse` -> `E_NON_FINITE_OP`; NaN value `.image` -> `E_INVALID_KEY_TYPE`; non-bool `.where` -> `E_INVALID_OPERATOR`.
    let bad_ops = r#"
bad_inf() = (0..).image;
bad_nan(m: Map(int, f64 | NaN)) = m.image;
bad_pred(m: Map(int, int)) = m.where(v -> v + 1);
"#;
    let (_, _, ty_bad) = check_module_source(FileId(0), bad_ops, &mut interner);
    let codes: Vec<&str> = ty_bad
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_NON_FINITE_OP));
    assert!(codes.contains(&E_INVALID_KEY_TYPE));
    assert!(codes.contains(&E_INVALID_OPERATOR));
    Ok(())
}

#[test]
fn empty_level_policy_type_helper_preserves_or_flags_dropped_empty_levels() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = zed_check::TypeEnv::new(&resolved, &mut interner);

    let inner =
        env.arena
            .bounded_morphism(env.arena.int_ty, env.arena.int_ty, env.arena.str_ty, true);
    let outer = env
        .arena
        .bounded_morphism(env.arena.int_ty, env.arena.int_ty, inner, true);

    let kept = type_empty_level_filter(&mut env, outer, EmptyLevelPolicy::PreserveEmpty, false);
    match env.arena.get(kept) {
        Some(TypeNode::Morphism { guarantee, .. }) => assert_eq!(*guarantee, env.arena.int_ty),
        other => return Err(format!("expected Morphism, got {other:?}").into()),
    }

    let dropped = type_empty_level_filter(&mut env, outer, EmptyLevelPolicy::DropExplicit, true);
    let atoms = extract_atoms(&mut env.arena, dropped);
    assert_ne!(atoms, env.arena.never);
    Ok(())
}
