//! End-to-end `group-check` + `remap-zir` + `KernelOracle` parity tests covering
//! `.group`, nested morphism inference, `classes(links)`, level-name propagation
//! (`§6.3`), and calculus-register `as`/`into` elaboration (`R3-02a`).

use std::error::Error;

use zed_check::diag::E_INVALID_OPERATOR;
use zed_check::{
    ConservationOutcome, E_REMAP_COLLISION, E_REMAP_UNPROVED_INJECTIVE, LevelNameSource, TypeEnv,
    check_as_into_source, check_module_source, check_truncate_conservation,
    elaborate_module_source, infer_nested_morphism, lower_as_into_to_zir_and_kernel,
    parse_as_into_clause, peel_morphism_levels, propagate_level_names, reduction_op_word,
};
use zed_domains::{Bound, Interval};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_zir::{NodeKind, PrimOp, RemapMoveKind, ZirCatalogEntry};

type TestRes = Result<(), Box<dyn Error>>;

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fam_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn group_and_classes_end_to_end_zir_and_kernel_parity() -> TestRes {
    let src = r#"
test_group() -> int = {
    local m = Map((1, 10), (2, 15), (3, 20), (4, 25));
    local g1 = m.group(v -> v mod 2);
    local g2 = m.group((k, v) -> k mod 2);
    local evens = g1[0] else #notFound -> Map();
    local odds = g2[1] else #notFound -> Map();
    local arr_g = [10, 11, 12].group(v -> v mod 2);
    local a0 = arr_g[0] else #notFound -> Map();
    local set_g = Set(1, 2, 3, 4).group(v -> v mod 2);
    local s1 = set_g[1] else #notFound -> Map();
    local e1 = evens[1] else #notFound -> 0;
    local o3 = odds[3] else #notFound -> 0;
    local a2 = a0[2] else #notFound -> 0;
    local s3 = s1[3] else #notFound -> 0;
    e1 + o3 + a2 + s3
};

test_classes_all_forms() -> int = {
    local p1 = classes([(3, 1), (5, 3), (4, 2)]);
    local p2 = classes(Map((3, 1), (5, 3), (4, 2)));
    local p3 = classes(Map((3, Set(1, 5)), (4, Set(2))));
    local p4 = classes(Map((3, [1, 5]), (4, [2])));
    local c1 = (p1[1] else #notFound -> Map()).count;
    local c2 = (p2[2] else #notFound -> Map()).count;
    local c3 = (p3[1] else #notFound -> Map()).count;
    local c4 = (p4[2] else #notFound -> Map()).count;
    c1 + c2 + c3 + c4
};

main() -> int = test_group() + test_classes_all_forms();
"#;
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
        .ok_or("missing main")?;
    // test_group: 10 + 20 + 12 + 3 = 45
    // test_classes_all_forms: 3 + 2 + 3 + 2 = 10
    assert_eq!(val, int_v(55));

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
    assert!(prims.contains(&PrimOp::Group));
    assert!(prims.contains(&PrimOp::Classes));
    assert!(elab.module.remaps.iter().any(|r| {
        r.cert
            .as_ref()
            .is_some_and(|c| c.entry == ZirCatalogEntry::WideningResidue)
    }));

    // Negative test: `classes` on scalar emits `E_INVALID_OPERATOR`.
    let (_, _, ty_bad) = check_module_source(FileId(0), "bad() = classes(42);\n", &mut interner);
    assert!(
        ty_bad
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code == E_INVALID_OPERATOR)
    );
    Ok(())
}

#[test]
fn level_name_propagation_and_operator_words_follow_spec_section_6_3() {
    assert_eq!(reduction_op_word("+"), "sum");
    assert_eq!(reduction_op_word("*"), "product");
    assert_eq!(reduction_op_word("++"), "concat");
    assert_eq!(reduction_op_word("&&"), "all");
    assert_eq!(reduction_op_word("||"), "any");
    assert_eq!(reduction_op_word("-"), "difference");
    assert_eq!(reduction_op_word("/"), "quotient");
    assert_eq!(reduction_op_word("^"), "power");
    assert_eq!(reduction_op_word("div"), "intQuotient");
    assert_eq!(reduction_op_word("mod"), "remainder");
    assert_eq!(reduction_op_word("unknown"), "reduce");

    let names = propagate_level_names(&[
        LevelNameSource::Explicit("row".to_string()),
        LevelNameSource::SourceBinder("row".to_string()),
        LevelNameSource::SourceBinder("row".to_string()),
        LevelNameSource::Unnamed,
        LevelNameSource::ReductionOp {
            op: "+".to_string(),
            leaf: Some("amount".to_string()),
        },
        LevelNameSource::ReductionOp {
            op: "*".to_string(),
            leaf: None,
        },
        LevelNameSource::NamedReducer {
            name: "merge".to_string(),
            leaf: Some("item".to_string()),
        },
        LevelNameSource::NamedReducer {
            name: "merge".to_string(),
            leaf: None,
        },
    ]);
    assert_eq!(
        names,
        vec![
            "row",
            "row_2",
            "row_3",
            "_",
            "sum_amount",
            "product",
            "merge_item",
            "merge",
        ]
    );
}

#[test]
fn calculus_as_into_repack_transpose_widen_and_reduced_truncate_zir_and_kernel_parity() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let never = env.arena.never;

    // 1. Repack 2D transpose (`m as r -> c -> v into c -> r -> v`): layout-preserving bijection (#429)!
    let mat_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let (levels, leaf) = peel_morphism_levels(&mut env.arena, mat_ty, 2);
    assert_eq!(levels.len(), 2);
    assert_eq!(leaf, int_ty);

    let checked_transpose = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into c -> r -> v",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(
        checked_transpose.diags.is_empty(),
        "{:?}",
        checked_transpose.diags
    );
    assert_eq!(checked_transpose.move_kind, RemapMoveKind::Repack);
    assert_eq!(checked_transpose.level_names, vec!["c", "r", "v"]);

    let elab_tr = lower_as_into_to_zir_and_kernel(&checked_transpose, &env.arena, &mut interner)?;
    assert!(elab_tr.module.remaps[0].is_layout_bijection());
    assert!(elab_tr.module.remaps[0].is_fusible_logical_op());
    let mat_val = fam_of(vec![
        (
            int_v(0),
            fam_of(vec![(int_v(1), int_v(10)), (int_v(2), int_v(20))]),
        ),
        (int_v(1), fam_of(vec![(int_v(1), int_v(30))])),
    ]);
    let tr_val = elab_tr.eval_on(mat_val.clone(), &mut interner)?;
    assert_eq!(
        tr_val,
        fam_of(vec![
            (
                int_v(1),
                fam_of(vec![(int_v(0), int_v(10)), (int_v(1), int_v(30))])
            ),
            (int_v(2), fam_of(vec![(int_v(0), int_v(20))])),
        ])
    );

    // 2. Widen (`m as k -> v into bucket: v mod 2 -> k -> v`).
    let flat_ty = infer_nested_morphism(&mut env.arena, &[(never, int_ty)], int_ty, true);
    let checked_widen = check_as_into_source(
        FileId(0),
        "m as k -> v into bucket: v mod 2 -> k -> v",
        flat_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(checked_widen.diags.is_empty(), "{:?}", checked_widen.diags);
    assert_eq!(checked_widen.move_kind, RemapMoveKind::Widen);
    assert_eq!(checked_widen.level_names, vec!["bucket", "k", "v"]);
    let elab_widen = lower_as_into_to_zir_and_kernel(&checked_widen, &env.arena, &mut interner)?;
    let flat_val = fam_of(vec![
        (int_v(1), int_v(10)),
        (int_v(2), int_v(11)),
        (int_v(3), int_v(12)),
    ]);
    assert_eq!(
        elab_widen.eval_on(flat_val, &mut interner)?,
        fam_of(vec![
            (
                int_v(0),
                fam_of(vec![(int_v(1), int_v(10)), (int_v(3), int_v(12))])
            ),
            (int_v(1), fam_of(vec![(int_v(2), int_v(11))])),
        ])
    );

    // 3. Truncate with explicit reduction `m as r -> c -> v into r -> v >< (+)`.
    let checked_red = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v >< (+)",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(checked_red.diags.is_empty(), "{:?}", checked_red.diags);
    assert_eq!(
        checked_red.move_kind,
        RemapMoveKind::Truncate { reduced: true }
    );
    assert_eq!(checked_red.level_names, vec!["r", "sum_v"]);
    let elab_red = lower_as_into_to_zir_and_kernel(&checked_red, &env.arena, &mut interner)?;
    assert_eq!(
        elab_red.eval_on(mat_val, &mut interner)?,
        fam_of(vec![(int_v(0), int_v(30)), (int_v(1), int_v(30))])
    );

    // 4. Truncate singleton inner level (`0..=0`) is allowed without reduction.
    let single_ty = env.arena.int_interval(Interval::closed(
        Bound::Finite(Int::zero()),
        Bound::Finite(Int::zero()),
    ));
    let single_mat = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, single_ty)],
        int_ty,
        true,
    );
    let checked_single = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v",
        single_mat,
        &mut env,
        &mut interner,
    )?;
    assert!(
        checked_single.diags.is_empty(),
        "{:?}",
        checked_single.diags
    );
    assert_eq!(
        checked_single.move_kind,
        RemapMoveKind::Truncate { reduced: false }
    );

    // 5. Unreduced non-singleton truncate rejected with `E_REMAP_COLLISION` and refused by ZIR lowering!
    let checked_bad = check_as_into_source(
        FileId(0),
        "m as r -> c -> v into r -> v",
        mat_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(
        checked_bad
            .diags
            .iter()
            .any(|d| d.code == E_REMAP_COLLISION)
    );
    assert!(lower_as_into_to_zir_and_kernel(&checked_bad, &env.arena, &mut interner).is_err());

    // 6. Direct `check_truncate_conservation` & `parse_as_into_clause` negative checks.
    assert!(matches!(
        check_truncate_conservation(
            &mut env,
            &interner,
            None,
            int_ty,
            single_ty,
            false,
            Span::synthetic()
        ),
        ConservationOutcome::CollisionFree(_)
    ));
    let str_ty = env.arena.str_ty;
    assert!(matches!(
        check_truncate_conservation(
            &mut env,
            &interner,
            None,
            int_ty,
            str_ty,
            false,
            Span::synthetic()
        ),
        ConservationOutcome::Rejected
    ));
    assert!(
        env.diags
            .iter()
            .any(|d| d.code == E_REMAP_UNPROVED_INJECTIVE)
    );
    assert!(parse_as_into_clause(FileId(0), "not a clause", &mut interner).is_err());
    Ok(())
}

#[test]
fn tupled_key_as_into_lowering_and_kernel_parity() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let int_ty = env.arena.int_ty;
    let never = env.arena.never;
    let pair_ty = env.arena.tuple([int_ty, int_ty]);
    let flat_pair_map_ty = env.arena.bounded_morphism(never, pair_ty, int_ty, true);
    let nested_map_ty = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );

    // 1. Flat 1-level `Map((int, int), int)` -> 1-level `Map((int, int), int)` with arithmetic.
    let ck_flat = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into (c + 1, r) -> v",
        flat_pair_map_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_flat.diags.is_empty(), "{:?}", ck_flat.diags);
    let elab_flat = lower_as_into_to_zir_and_kernel(&ck_flat, &env.arena, &mut interner)?;
    let flat_val = fam_of(vec![(Value::Tuple(vec![int_v(1), int_v(2)]), int_v(10))]);
    assert_eq!(
        elab_flat.eval_on(flat_val.clone(), &mut interner)?,
        fam_of(vec![(Value::Tuple(vec![int_v(3), int_v(1)]), int_v(10))])
    );

    // 2. Nested 2-level `Map(int, Map(int, int))` -> 1-level `Map((int, int), int)`.
    let ck_pack = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into (c, r) -> v",
        nested_map_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_pack.diags.is_empty(), "{:?}", ck_pack.diags);
    let elab_pack = lower_as_into_to_zir_and_kernel(&ck_pack, &env.arena, &mut interner)?;
    let nested_val = fam_of(vec![(int_v(1), fam_of(vec![(int_v(2), int_v(10))]))]);
    assert_eq!(
        elab_pack.eval_on(nested_val, &mut interner)?,
        fam_of(vec![(Value::Tuple(vec![int_v(2), int_v(1)]), int_v(10))])
    );

    // 3. Flat 1-level `Map((int, int), int)` -> unpacked 2-level `Map(int, Map(int, int))`.
    let ck_unpack = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into c -> r -> v",
        flat_pair_map_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_unpack.diags.is_empty(), "{:?}", ck_unpack.diags);
    let elab_unpack = lower_as_into_to_zir_and_kernel(&ck_unpack, &env.arena, &mut interner)?;
    assert_eq!(
        elab_unpack.eval_on(flat_val, &mut interner)?,
        fam_of(vec![(int_v(2), fam_of(vec![(int_v(1), int_v(10))]))])
    );

    // 4. Flat 1-level `Map((int, int), int)` -> reduced truncation `into r -> v >< (+)`.
    let ck_red = check_as_into_source(
        FileId(0),
        "m as (r, c) -> v into r -> v >< (+)",
        flat_pair_map_ty,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_red.diags.is_empty(), "{:?}", ck_red.diags);
    let elab_red = lower_as_into_to_zir_and_kernel(&ck_red, &env.arena, &mut interner)?;
    let flat_two = fam_of(vec![
        (Value::Tuple(vec![int_v(1), int_v(2)]), int_v(10)),
        (Value::Tuple(vec![int_v(1), int_v(3)]), int_v(20)),
    ]);
    assert_eq!(
        elab_red.eval_on(flat_two, &mut interner)?,
        fam_of(vec![(int_v(1), int_v(30))])
    );
    Ok(())
}
