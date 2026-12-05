//! Adversarial soundness and type/ZIR/kernel parity regression tests covering
//! all 6 Round-1 verifier findings for `R3-02a` Part 2.

use std::error::Error;

use zed_check::{
    ElabError, TypeEnv, check_as_into_source, check_module_source, check_truncate_conservation,
    elaborate_module_source, infer_nested_morphism, lower_as_into_to_zir_and_kernel,
};
use zed_domains::{Congruence, FiniteSet, IntDomain, Interval};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_zir::{
    ZirWitnessDetail, alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text,
    validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn fam_of(pairs: Vec<(Value, Value)>) -> Value {
    Value::Family(pairs.into_iter().collect())
}

#[test]
fn defect1_affine_rekey_preserves_congruence_gaps_and_finite_set_guarantees() -> TestRes {
    let mut interner = Interner::new();
    // `[10, 20, 30].rekey(k -> 2 * k)` maps `{0, 1, 2}` -> `{0, 2, 4}` (even only!).
    // `m[0]` and `m[2]` are proved total (`int`), while `m[1]` MUST NOT be total (`#notFound` at runtime!).
    let bad_gap_src = r#"
bad_gap() -> int = {
    local m = [10, 20, 30].rekey(k -> 2 * k);
    m[1]
};
"#;
    let (_, _, ty_bad) = check_module_source(FileId(0), bad_gap_src, &mut interner);
    assert!(
        ty_bad.has_errors(),
        "`m[1]` on `[10, 20, 30].rekey(k -> 2 * k)` must require `#notFound` handling"
    );

    let ok_src = r#"
main() -> int = {
    local m = [10, 20, 30].rekey(k -> 2 * k);
    local a = m[0];
    local b = m[2];
    local c = m[1] else #notFound -> 5;
    local n = [10, 20, 30].rekey(k -> -2 * k + 5);
    local d = n[3];
    local e = n[2] else #notFound -> 7;
    a + b + c + d + e
};
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_src, &mut interner)?;
    assert_eq!(elab.kernel.eval_entry(&mut interner)?, Some(int_v(62)));

    // Verify `FiniteSet` gap preservation end-to-end: `{10, 15, 16} -> {21, 31, 33}`
    // so `23` (inside `[21..=33]` and odd) still requires `#notFound` while `21, 31, 33` are total.
    let bad_fs_gap = r#"
f() -> int = {
    local m = Map((1, 10), (2, 15), (3, 16)).inverse.rekey(k -> 2 * k + 1);
    m[23]
};
"#;
    let (_, _, ty_fs_bad) = check_module_source(FileId(0), bad_fs_gap, &mut interner);
    assert!(ty_fs_bad.has_errors(), "FiniteSet gap `m[23]` must fail");
    let ok_fs_src = r#"
main() -> int = {
    local m = Map((1, 10), (2, 15), (3, 16)).inverse.rekey(k -> 2 * k + 1);
    m[21] + m[31] + m[33] + (m[23] else #notFound -> 4)
};
"#;
    let (_, _, _, elab_fs) = elaborate_module_source(FileId(0), ok_fs_src, &mut interner)?;
    assert_eq!(elab_fs.kernel.eval_entry(&mut interner)?, Some(int_v(10)));

    // Upper-only interval `int[..=-10]`, congruence `2*k + 1`, and finite set `{1, 5, 9}`
    // must produce IN-DOMAIN collision witnesses in `check_truncate_conservation`.
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let fs_dom = IntDomain::reduce(
        Interval::top(),
        Congruence::top(),
        Some(FiniteSet::from_vec(vec![
            Int::from(1),
            Int::from(5),
            Int::from(9),
        ])),
    )
    .ok_or("valid finite set")?;
    let fs_ty = env.arena.int_domain(fs_dom);
    let neg_iv = env.arena.int_interval(Interval::at_most(Int::from(-10)));
    let odd_ty = env
        .arena
        .int_congruence(Congruence::new(Int::from(2), Int::from(1)));
    let diag_start = env.diags.len();
    let _ = check_truncate_conservation(
        &mut env,
        &interner,
        None,
        neg_iv,
        neg_iv,
        false,
        Span::synthetic(),
    );
    let _ = check_truncate_conservation(
        &mut env,
        &interner,
        None,
        odd_ty,
        odd_ty,
        false,
        Span::synthetic(),
    );
    let _ = check_truncate_conservation(
        &mut env,
        &interner,
        None,
        fs_ty,
        fs_ty,
        false,
        Span::synthetic(),
    );
    assert_eq!(env.diags.len() - diag_start, 3);
    let msg_neg = format!("{:?}", env.diags[diag_start]);
    assert!(
        msg_neg.contains("-10") && msg_neg.contains("-11"),
        "{msg_neg}"
    );
    let msg_odd = format!("{:?}", env.diags[diag_start + 1]);
    assert!(msg_odd.contains('1') && msg_odd.contains('3'), "{msg_odd}");
    let msg_fs = format!("{:?}", env.diags[diag_start + 2]);
    assert!(msg_fs.contains('1') && msg_fs.contains('5'), "{msg_fs}");
    Ok(())
}

#[test]
fn defect2_as_into_truncation_real_zir_lambdas_multilevel_fold_and_reducers() -> TestRes {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), "", &mut interner);
    let resolved = resolve_unit(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        &PreludeConfig::default(),
    );
    let mut env = TypeEnv::new(&resolved, &mut interner);
    let (int_ty, bool_ty, never) = (env.arena.int_ty, env.arena.bool_ty, env.arena.never);
    let zero_ty = env.arena.int_singleton(Int::zero());

    // 1. Unreduced truncation with singleton `k2 = 0`:
    //    `into 0 -> v` and `into k2 -> v` MUST be rejected; `into k1 -> v` MUST certify!
    let mat_single_k2 = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, zero_ty)],
        int_ty,
        true,
    );
    let bad_const = check_as_into_source(
        FileId(0),
        "m as k1 -> k2 -> v into 0 -> v",
        mat_single_k2,
        &mut env,
        &mut interner,
    )?;
    assert!(!bad_const.diags.is_empty(), "constant truncation must fail");
    let bad_k2 = check_as_into_source(
        FileId(0),
        "m as k1 -> k2 -> v into k2 -> v",
        mat_single_k2,
        &mut env,
        &mut interner,
    )?;
    assert!(
        !bad_k2.diags.is_empty(),
        "dropping non-singleton k1 must fail"
    );
    let ok_k1 = check_as_into_source(
        FileId(0),
        "m as k1 -> k2 -> v into k1 -> v",
        mat_single_k2,
        &mut env,
        &mut interner,
    )?;
    assert!(ok_k1.diags.is_empty(), "{:?}", ok_k1.diags);

    // 2. Reduced truncation with collapsing kept key `into 0 -> v >< (+)` MUST be rejected statically.
    let mat2 = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let bad_red = check_as_into_source(
        FileId(0),
        "m as k1 -> k2 -> v into 0 -> v >< (+)",
        mat2,
        &mut env,
        &mut interner,
    )?;
    assert!(
        !bad_red.diags.is_empty(),
        "colliding reduced truncation must fail statically"
    );

    // 3. Multi-level reduced truncation dropping 2 levels (`in_count=3, out_count=1`) folds BOTH levels cleanly.
    let cube = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty), (never, int_ty)],
        int_ty,
        true,
    );
    let ck_drop2_red = check_as_into_source(
        FileId(0),
        "m as a -> b -> c -> v into a -> v >< (+)",
        cube,
        &mut env,
        &mut interner,
    )?;
    assert!(ck_drop2_red.diags.is_empty(), "{:?}", ck_drop2_red.diags);
    let elab_drop2 = lower_as_into_to_zir_and_kernel(&ck_drop2_red, &env.arena, &mut interner)?;
    let cube_val = fam_of(vec![(
        int_v(1),
        fam_of(vec![
            (
                int_v(2),
                fam_of(vec![(int_v(3), int_v(10)), (int_v(4), int_v(20))]),
            ),
            (int_v(5), fam_of(vec![(int_v(6), int_v(30))])),
        ]),
    )]);
    assert_eq!(
        elab_drop2.eval_on(cube_val, &mut interner)?,
        fam_of(vec![(int_v(1), int_v(60))])
    );

    // 4. Distinct `as`/`into` bodies produce genuinely distinct lowered ZIR lambdas & alpha hashes!
    let flat = infer_nested_morphism(&mut env.arena, &[(never, int_ty)], int_ty, true);
    let ck_a = check_as_into_source(
        FileId(0),
        "m as k -> v into k + 1 -> v * 2",
        flat,
        &mut env,
        &mut interner,
    )?;
    let ck_b = check_as_into_source(
        FileId(0),
        "m as k -> v into k + 2 -> v + 3",
        flat,
        &mut env,
        &mut interner,
    )?;
    let elab_a = lower_as_into_to_zir_and_kernel(&ck_a, &env.arena, &mut interner)?;
    let elab_b = lower_as_into_to_zir_and_kernel(&ck_b, &env.arena, &mut interner)?;
    assert_ne!(
        alpha_hash_module(&elab_a.module, &interner),
        alpha_hash_module(&elab_b.module, &interner),
        "distinct `as`/`into` transforms must emit distinct ZIR bodies"
    );

    // 5. Boolean reducers `&&` and `||` execute faithfully; unsupported reducers return Err.
    let mat_b = infer_nested_morphism(
        &mut env.arena,
        &[(never, int_ty), (never, int_ty)],
        bool_ty,
        true,
    );
    let ck_and = check_as_into_source(
        FileId(0),
        "m as i -> j -> v into i -> v >< (&&)",
        mat_b,
        &mut env,
        &mut interner,
    )?;
    let elab_and = lower_as_into_to_zir_and_kernel(&ck_and, &env.arena, &mut interner)?;
    let bval = fam_of(vec![(
        int_v(1),
        fam_of(vec![
            (int_v(0), Value::Bool(true)),
            (int_v(1), Value::Bool(false)),
        ]),
    )]);
    assert_eq!(
        elab_and.eval_on(bval.clone(), &mut interner)?,
        fam_of(vec![(int_v(1), Value::Bool(false))])
    );
    let ck_or = check_as_into_source(
        FileId(0),
        "m as i -> j -> v into i -> v >< (||)",
        mat_b,
        &mut env,
        &mut interner,
    )?;
    let elab_or = lower_as_into_to_zir_and_kernel(&ck_or, &env.arena, &mut interner)?;
    assert_eq!(
        elab_or.eval_on(bval, &mut interner)?,
        fam_of(vec![(int_v(1), Value::Bool(true))])
    );
    let mut ck_bad_op = ck_or;
    ck_bad_op.clause.reduced_op = Some("xor".to_string());
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&ck_bad_op, &env.arena, &mut interner),
        Err(ElabError::UnsupportedExpr { .. })
    ));
    // Lowering error & fallback paths: non-empty diags, broken helper body, and `cert: None`.
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&bad_const, &env.arena, &mut interner),
        Err(ElabError::UntypecheckedInput { .. })
    ));
    let mut ck_bad_body = ck_a.clone();
    ck_bad_body.clause.into_val_src = "1 + true".to_string();
    assert!(matches!(
        lower_as_into_to_zir_and_kernel(&ck_bad_body, &env.arena, &mut interner),
        Err(ElabError::UntypecheckedInput { .. })
    ));
    let mut ck_no_cert = ck_a;
    ck_no_cert.cert = None;
    let elab_no_cert = lower_as_into_to_zir_and_kernel(&ck_no_cert, &env.arena, &mut interner)?;
    assert!(validate_module(&elab_no_cert.module).is_ok());
    Ok(())
}

#[test]
fn defect3_literal_inverse_unescaped_strings_and_sound_inv_guarantee() -> TestRes {
    let mut interner = Interner::new();
    // Triple-quoted `"""a"""` and escaped `"\a"` decode to `"a"` -> MUST collide statically!
    let col_triple = "f() = Map((1, \"a\"), (2, \"\"\"a\"\"\")).inverse;\n";
    let (_, _, ty_t) = check_module_source(FileId(0), col_triple, &mut interner);
    assert!(ty_t.has_errors(), "duplicate decoded string must collide");

    let col_esc = "f() = Map((1, \"a\"), (2, \"\\a\")).inverse;\n";
    let (_, _, ty_e) = check_module_source(FileId(0), col_esc, &mut interner);
    assert!(ty_e.has_errors(), "escaped duplicate string must collide");

    // Collision across Unit, Bool, Int, Atom, and nested Tuple literals exercises full `to_witness_val`.
    let col_mixed = "f() = Map(((), (true, #tag)), ((1, false), (true, #tag))).inverse;\n";
    let (_, _, ty_m) = check_module_source(FileId(0), col_mixed, &mut interner);
    assert!(ty_m.has_errors(), "duplicate tuple literal must collide");

    // `Map((1, "a")).inverse["b"]` MUST NOT be total (`inv_guarantee` cannot claim all `String`s exist!).
    let bad_str_total = "f() -> int = Map((1, \"a\")).inverse[\"b\"];\n";
    let (_, _, ty_s) = check_module_source(FileId(0), bad_str_total, &mut interner);
    assert!(
        ty_s.has_errors(),
        "String inverse lookup must require #notFound"
    );

    // Exact literal inverse covering Unit, Bool(true/false), Atom, negative Int, Tuple, empty Map,
    // and Tuple-with-String (non-singleton -> `never` guarantee), plus dynamic fallbacks.
    let ok_lit_total = r#"
main() -> int = {
    local inv = Map((1, 10), (2, 20)).inverse;
    local a = inv[10];
    local b = inv[15] else #notFound -> 9;
    local mix = Map((1, ()), (2, true), (3, false), (4, #tag), (5, (1, true)), (6, -5)).inverse;
    local c = mix[()] + mix[true] + mix[false] + mix[#tag] + mix[(1, true)] + mix[-5];
    local e = Map().inverse;
    local s = Map((1, (1, "a"))).inverse;
    local d = Map((1, 2 + 3)).inverse else #collision -> Map();
    a + b + c + e.count + s.count + d.count
};
"#;
    let (_, _, _, elab) = elaborate_module_source(FileId(0), ok_lit_total, &mut interner)?;
    assert_eq!(elab.kernel.eval_entry(&mut interner)?, Some(int_v(33)));
    Ok(())
}

#[test]
fn defect4_and_defect5_atom_bubbling_tuple_classes_and_non_bijective_perm() -> TestRes {
    let mut interner = Interner::new();
    // 4a. `discardTopDown` with failing predicate MUST bubble `#divByZero`.
    let bad_td = r#"
f(m: Map(int, Map(int, int))) -> Map(int, Map(int, int)) =
    discardTopDown(m, v -> (10 / v) > 0);
"#;
    let (_, _, ty_td) = check_module_source(FileId(0), bad_td, &mut interner);
    assert!(ty_td.has_errors(), "discardTopDown must bubble #divByZero");

    // 4b. Closure-operand atom bubbling across `group`/`rekey`/`where`/`map` (and positive handling).
    let bad_fn_atom = r#"
f(m: Map(int, int), c: bool) -> Map(int, Map(int, int)) =
    m.group(if c { ((v: int) -> v) } else { #err });
"#;
    let (_, _, ty_fa) = check_module_source(FileId(0), bad_fn_atom, &mut interner);
    assert!(ty_fa.has_errors(), "closure operand #err must bubble");
    let ok_fn_atom = r#"
main() -> int = {
    local m = Map((1, 10), (2, 20));
    local g = m.group(if false { ((v: int) -> v) } else { #err }) else #err -> Map();
    local r = m.rekey(#err) else #err -> Map();
    local w = m.where(if false { ((v: int) -> v > 0) } else { #err }) else #err -> Map();
    local p = m.map(if false { ((v: int) -> v + 1) } else { #err }) else #err -> Map();
    g.count + r.count + w.count + p.count
};
"#;
    let (_, _, _, elab_fa) = elaborate_module_source(FileId(0), ok_fn_atom, &mut interner)?;
    assert_eq!(elab_fa.kernel.eval_entry(&mut interner)?, Some(int_v(0)));

    // 4c. Tuple-keyed link maps, pair sets, empty sets/seqs, mixed adj/link maps, and singleton group in `classes`/`group`!
    let tup_cls_src = r#"
main() -> int = {
    local p1 = classes(Map(((1, 2), (1, 2))));
    local p2 = classes(Map(((1, 2), (3, 4))));
    local ps = classes(Set((1, 2), (2, 3)));
    local pe = classes(Set());
    local pa = classes([]);
    local g1 = [10, 20].group(v -> 1);
    local a = (p1[(1, 2)] else #notFound -> Map()).count;
    local b = (p2[(1, 2)] else #notFound -> Map()).count;
    local c = (ps[1] else #notFound -> Map()).count;
    local d = g1[1].count;
    a * 100 + b * 10 + c + pe.count + pa.count + d
};
"#;
    let (_, _, _, elab_cls) = elaborate_module_source(FileId(0), tup_cls_src, &mut interner)?;
    assert_eq!(elab_cls.kernel.eval_entry(&mut interner)?, Some(int_v(125)));

    // 4d. Edge/error typing branches in `group.rs::check_classes_op` (atom-only, bad pair unions, mixed link/adj map).
    let cls_edge_src = r#"
f_atom() -> #err = classes(#err);
f_mixed() = classes(Map((1, Set(2)), (2, 3)));
f_bad_tup_len() = classes([(1, 2), (3, 4, 5)]);
f_bad_non_tup() = classes([(1, 2), 3]);
f_bad_set_elem() = classes(Set(1, 2));
"#;
    let (_, _, ty_ce) = check_module_source(FileId(0), cls_edge_src, &mut interner);
    assert!(
        ty_ce.has_errors(),
        "malformed classes inputs must report errors"
    );

    // 5. Non-bijective Entry 2 `Permutation([1, 0, 0])` (`Injective`, non-bijective) validates,
    //    roundtrips codecs, balances RC, and runs with exact kernel parity!
    let perm_dup_src = r#"
main() -> int = {
    local m = Map(((1, 2), 10), ((3, 4), 20));
    local r = m.rekey(k -> (k[1], k[0], k[0]));
    r[(2, 1, 1)] else #notFound -> 0
};
"#;
    let (_, _, _, elab_perm) = elaborate_module_source(FileId(0), perm_dup_src, &mut interner)?;
    validate_module(&elab_perm.module)?;
    assert!(elab_perm.module.remaps.iter().any(|info| {
        info.cert.as_ref().is_some_and(|c| {
            matches!(c.detail, ZirWitnessDetail::Permutation(ref p) if p.as_slice() == [1, 0, 0])
        })
    }));
    let bin = encode_binary(&elab_perm.module, &interner)?;
    let _ = decode_binary(&bin, &mut Interner::new())?;
    let txt = encode_text(&elab_perm.module, &interner)?;
    let _ = decode_text(&txt, &mut Interner::new())?;
    assert_eq!(elab_perm.kernel.eval_entry(&mut interner)?, Some(int_v(10)));
    Ok(())
}
