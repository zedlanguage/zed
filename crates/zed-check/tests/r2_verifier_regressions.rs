//! Regression tests covering every R2-01 verifier audit item:
//! - Linear depth-30 diamond `struct` `import` expansion + `L2.12a` import+own dedup/rejection
//! - Zero-threshold `OverloadBuckets` straddle (`N = 1..=12`), defaulted `params[0]`,
//!   `AtomPayload`, `TupleArity`, Phase 1 atom dispatch, and `Resolution::Ufcs`
//! - Overload coherence: cross-arity defaults, reordered named params, first-class
//!   overload arrow narrowing, and disjoint `Int` interval sweep-line
//! - Infix precedence LHS `-1` guard and right/left spine nested repair verification
//! - Narrowed union-of-records `with` updates

use std::error::Error;
use std::fmt::Write;

use zed_check::check_module_source;
use zed_check::diag::{
    E_DUPLICATE_FIELD, E_INFIX_PRECEDENCE, E_OVERLOAD_OVERLAP, E_TYPE_MISMATCH, E_UNKNOWN_TYPE,
};
use zed_intern::Interner;
use zed_span::FileId;

fn check(src: &str) -> Result<(Interner, zed_check::TypedUnit), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors).into());
    }
    if resolved.has_errors() {
        return Err(format!("resolve errors: {:?}", resolved.errors).into());
    }
    Ok((interner, typed))
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&'static str> {
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

#[test]
fn diamond_struct_depth_30_and_l2_12a_import_own_dedup_rules() -> Result<(), Box<dyn Error>> {
    // 1. Depth-30 diamond `struct` import chain completes in linear O(D) time (no 2^30 blowup).
    let mut diamond = String::from("struct D0 { base: int }\n");
    for d in 1..=30 {
        let prev = d - 1;
        let _ = writeln!(
            diamond,
            "struct D{d} {{ import D{prev}, import D{prev}, f{d}: int }}"
        );
    }
    diamond.push_str("read_top(x: D30) -> int = x.base + x.f1 + x.f30;\n");
    let (_, dt) = check(&diamond)?;
    assert!(
        !dt.has_errors(),
        "unexpected depth-30 diamond errors: {:?}",
        dt.diags.as_slice()
    );

    // 2. `L2.12a`: import + own with equivalent type succeeds (and own default applies).
    let ok_own = r#"
struct Point { x: int, y: int }
struct S { import Point, x: int = 5 }
mk() -> int = S(y: 2).x;
"#;
    let (_, t_ok) = check(ok_own)?;
    assert!(
        !t_ok.has_errors(),
        "unexpected: {:?}",
        t_ok.diags.as_slice()
    );

    // 3. `L2.12a`: import + own with conflicting type -> E_DUPLICATE_FIELD.
    let bad_conflict = "struct Point { x: int }\nstruct S { import Point, x: Utf8String }\n";
    let (_, t_conf) = check(bad_conflict)?;
    assert!(diag_codes(&t_conf).contains(&E_DUPLICATE_FIELD));

    // 4. `L2.12a`: import + TWO own fields with same name -> E_DUPLICATE_FIELD.
    let bad_own_dup = "struct Point { x: int }\nstruct S { import Point, x: int, x: int }\n";
    let mut dup_int = Interner::new();
    let (_, _, t_dup) = check_module_source(FileId(0), bad_own_dup, &mut dup_int);
    assert!(diag_codes(&t_dup).contains(&E_DUPLICATE_FIELD));

    // 5. Qualified `import Ghost.Point` must NOT silently match local `Point`.
    let bad_qual = "struct Point { x: int }\nstruct S { import Ghost.Point }\n";
    let mut qual_int = Interner::new();
    let (_, _, t_qual) = check_module_source(FileId(0), bad_qual, &mut qual_int);
    assert!(diag_codes(&t_qual).contains(&E_UNKNOWN_TYPE));
    Ok(())
}

#[test]
fn overload_buckets_straddle_defaults_payloads_tuples_phase1_and_ufcs() -> Result<(), Box<dyn Error>>
{
    // Straddle across sizes N = 1, 2, 7, 8, 9, 12 with defaulted params[0],
    // AtomPayload tags, TupleArity buckets, Phase 1 atom overloads, and UFCS calls.
    for n in [1usize, 2, 7, 8, 9, 12] {
        let mut src = String::new();
        for i in 0..n {
            let _ = writeln!(src, "f(k: {i}) -> int = {i};");
        }
        src.push_str("f(a: Utf8String = \"hi\", b: int) -> int = b;\n");
        src.push_str("f(p: #tagA(int)) -> int = 100;\n");
        src.push_str("f(p: #tagB(int)) -> int = 200;\n");
        src.push_str("f(t: (int, int)) -> int = { local a, _ = t; a };\n");
        src.push_str("f(t: (int, int, int)) -> int = { local a, _, _ = t; a };\n");
        src.push_str("use_f(x: #tagA(int)) -> int = f(0) + f(b: 42) + f(x) + f((1, 2)) + f((1, 2, 3)) + (0).f();\n");
        let (_, typed) = check(&src)?;
        assert!(
            !typed.has_errors(),
            "N={n} failed: {:?}",
            typed.diags.as_slice()
        );
    }

    // Verify no-match diagnostic on bucketed overload sets still emits clean error & notes.
    let mut bad_src = String::new();
    for i in 0..10 {
        let _ = writeln!(bad_src, "g(k: {i}) -> int = {i};");
    }
    bad_src.push_str("call_bad() -> int = g(true);\n");
    let (_, bt) = check(&bad_src)?;
    assert!(bt.has_errors());
    assert!(
        !bt.diags.as_slice()[0].labels.is_empty(),
        "expected candidate labels on bucketed no-match diagnostic"
    );
    Ok(())
}

#[test]
fn overload_coherence_defaults_reordered_names_codomain_narrowing_and_intervals()
-> Result<(), Box<dyn Error>> {
    // 1. Cross-arity default overlap (`f(x: { a: int })` vs `f(x: { b: int }, k: int = 0)`).
    let def_ov = r#"
f(x: { a: int }) -> int = x.a;
f(x: { b: int }, k: int = 0) -> int = x.b + k;
"#;
    let (_, t_def) = check(def_ov)?;
    assert!(
        diag_codes(&t_def).contains(&E_OVERLOAD_OVERLAP),
        "expected E_OVERLOAD_OVERLAP for default cross-arity overlap, got {:?}",
        diag_codes(&t_def)
    );

    // 2. Reordered named-parameter duplicate (`f(x: int, y: Utf8String)` vs `f(y: Utf8String, x: int)`).
    let reord_dup = r#"
h(x: int, y: Utf8String) -> int = x;
h(y: Utf8String, x: int) -> int = x + 1;
"#;
    let (_, t_rd) = check(reord_dup)?;
    assert!(
        diag_codes(&t_rd).contains(&E_OVERLOAD_OVERLAP),
        "expected E_OVERLOAD_OVERLAP for reordered named params, got {:?}",
        diag_codes(&t_rd)
    );

    // 2b. Disjoint reordered named params must PASS.
    let reord_ok = r#"
h(x: int, y: Utf8String) -> int = x;
h(y: bool, x: int) -> int = x + 1;
"#;
    let (_, t_rok) = check(reord_ok)?;
    assert!(
        !t_rok.has_errors(),
        "unexpected: {:?}",
        t_rok.diags.as_slice()
    );

    // 3. First-class overload narrowing rejects unsound `g: int -> int = f;`
    //    when `f(int[1..=10]) -> Utf8String` overrides `f(int) -> int`, while accepting
    //    `h: int -> int | Utf8String = f;` and `k: int[11..=20] -> int = f;`.
    let bad_widening = r#"
f(x: int) -> int = x;
f(x: int[1..=10]) -> Utf8String = "hi";
bad() -> int = {
    local g: int -> int = f;
    g(5)
};
"#;
    let (_, t_bw) = check(bad_widening)?;
    assert!(
        diag_codes(&t_bw).contains(&E_TYPE_MISMATCH),
        "expected E_TYPE_MISMATCH for unsound first-class overload narrowing, got {:?}",
        diag_codes(&t_bw)
    );

    let ok_narrow = r#"
f(x: int) -> int = x;
f(x: int[1..=10]) -> Utf8String = "hi";
good() -> int | Utf8String = {
    local h: int -> int | Utf8String = f;
    local k: int[11..=20] -> int = f;
    _ = k(15);
    h(5)
};
"#;
    let (_, t_okn) = check(ok_narrow)?;
    assert!(
        !t_okn.has_errors(),
        "unexpected: {:?}",
        t_okn.diags.as_slice()
    );

    // 4. Disjoint `Int` intervals sweep-line (no false overlaps) + overlapping interval detection.
    let mut iv_src = String::new();
    for i in 0..40 {
        let lo = i * 10;
        let hi = lo + 9;
        let _ = writeln!(iv_src, "band(x: int[{lo}..={hi}]) -> int = {i};");
    }
    let (_, t_iv) = check(&iv_src)?;
    assert!(
        !t_iv.has_errors(),
        "unexpected: {:?}",
        t_iv.diags.as_slice()
    );

    let bad_iv = r#"
ov(x: int[0..=10]) -> int = 1;
ov(x: int[5..=15]) -> int = 2;
"#;
    let (_, t_biv) = check(bad_iv)?;
    assert!(diag_codes(&t_biv).contains(&E_OVERLOAD_OVERLAP));
    Ok(())
}

#[test]
fn infix_precedence_lhs_neg_and_nested_spine_repairs_recheck_cleanly() -> Result<(), Box<dyn Error>>
{
    // 1. RHS negative literal is allowed; LHS `-1 ~mix~ 2` MUST emit E_INFIX_PRECEDENCE.
    let ok_rhs_neg = "mix(a: int, b: int) -> int = a + b;\nok() -> int = 1 ~mix~ -2;\n";
    let (_, t_ok) = check(ok_rhs_neg)?;
    assert!(
        !t_ok.has_errors(),
        "unexpected: {:?}",
        t_ok.diags.as_slice()
    );

    // 2. For every nested / prefix infix violation, BOTH offered repairs must apply cleanly
    //    AND re-typecheck with ZERO errors!
    let cases = [
        "mix(a: int, b: int) -> int = a + b;\nf() -> int = -1 ~mix~ 2;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int, d: int) -> int = a + b * c ~mix~ d;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int, d: int) -> int = a ~mix~ b * c + d;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int, d: int) -> int = a + (b * c) ~mix~ d;\n",
        "mix(a: int, b: int) -> int = a + b;\nf(a: int, b: int, c: int, d: int) -> int = a ~mix~ (b * c) + d;\n",
    ];
    for src in cases {
        let (_, typed) = check(src)?;
        let diag = typed
            .diags
            .as_slice()
            .iter()
            .find(|d| d.code == E_INFIX_PRECEDENCE)
            .ok_or_else(|| format!("expected E_INFIX_PRECEDENCE for:\n{src}"))?;
        assert_eq!(
            diag.repairs.len(),
            2,
            "expected 2 verified repairs for:\n{src}, got {:?}",
            diag.repairs
        );
        for repair in &diag.repairs {
            let patched = repair.apply(src, FileId(0))?;
            let (_, retyped) = check(&patched)?;
            assert!(
                !retyped.has_errors(),
                "repaired source still had errors!\noriginal:\n{src}\npatched:\n{patched}\ndiags: {:?}",
                retyped.diags.as_slice()
            );
        }
    }
    Ok(())
}

#[test]
fn narrowed_union_of_records_supports_with_update() -> Result<(), Box<dyn Error>> {
    let src = r#"
upd(r: { x: int, y: int } | { x: int, z: bool }) -> { x: int } =
    if !(r is { x: 0 }) {
        r with { x = 1 }
    } else {
        r
    };
"#;
    let (_, typed) = check(src)?;
    assert!(
        !typed.has_errors(),
        "unexpected narrowed union `with` errors: {:?}",
        typed.diags.as_slice()
    );

    // Multi-arg first-class overload narrowing, reordered named overload conflict,
    // and first-class intersection-arrow specificity / mixed-arity resolution.
    let multi_src = r#"
same_ret(x: int) -> int = x;
same_ret(x: int[1..=5]) -> int = x + 1;
multi_ov(x: int, y: int) -> int = x + y;
multi_ov(x: int[1..=5], y: int) -> bool = x == y;
mix_arity(x: int) -> int = x;
mix_arity(x: int, y: int) -> bool = x == y;
use_all(y: int) -> int = {
    local s = same_ret;
    local m = multi_ov;
    local ma = mix_arity;
    local a: int = s(3);
    local _b: int | bool = m(y, 1);
    local c: int = ma(7);
    a + c
};
"#;
    let (_, t_multi) = check(multi_src)?;
    assert!(
        !t_multi.has_errors(),
        "unexpected multi-arg/specificity errors: {:?}",
        t_multi.diags.as_slice()
    );

    let bad_zero = r#"
mix_arity(x: int) -> int = x;
mix_arity(x: int, y: int) -> bool = x == y;
bad() -> int = {
    local ma = mix_arity;
    ma()
};
"#;
    let (_, t_zero) = check(bad_zero)?;
    assert!(t_zero.has_errors());

    let bad_reorder = r#"
rn(a: int, b: bool) -> int = a;
rn(b: bool, a: int) -> int = a;
"#;
    let (_, t_reorder) = check(bad_reorder)?;
    assert!(diag_codes(&t_reorder).contains(&E_OVERLOAD_OVERLAP));
    Ok(())
}
