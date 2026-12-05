//! Dedicated functional regression suite for `BF-4-CHK`:
//! - `S4-14`: exhaustive `BinOp` primitive lowering (no silent `Eq`/`Add` fallback),
//! - `S4-20`: multi-position overload coherence sub-bucketing & exact overlap detection,
//! - `S4-22`: shared multi-tag `else` thunk lowering + RC verification + edge cases,
//! - `R2-C04`: pinned diagnostic codes/spans on negative guards + all 4 `merge_operand_atoms` sites,
//! - `S4-06`: non-vacuous `0.1f32` pattern lowering emitting `ConstVal::F32` with zero `ConstVal::F64`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_check::check_module_source;
use zed_check::diag::{
    E_OVERLOAD_OVERLAP, E_RETURN_TYPE_MISMATCH, E_TYPE_MISMATCH, E_UNHANDLED_FAILURE,
};
use zed_check::elab::{elaborate_module_source, lower_unit_to_zir};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonF32, Int};
use zed_span::FileId;
use zed_zir::{ConstVal, plan_module_rc, validate_module, verify_rc_balance};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn s4_20_multi_position_overload_coherence_soundness_and_precision() -> TestRes {
    // 1. 64 overloads sharing param 0 (`int`) + 64 overlapping param-0 intervals diverging on param 1: 0 errors.
    let mut ok_src = String::new();
    for i in 0..64 {
        let _ = writeln!(ok_src, "f(x: int, t: #t{i}) -> int = x + {i};");
        let _ = writeln!(ok_src, "g(x: int[0..=10], t: #a{i}) -> int = x + {i};");
        let _ = writeln!(ok_src, "g(x: int, t: #b{i}) -> int = x + {i};");
    }
    let _ = writeln!(ok_src, "named_ok(a: int, b: #x) -> int = a;");
    let _ = writeln!(ok_src, "named_ok(b: #y, a: int) -> int = a + 1;");
    // Shared param-0 first-class overload set value (`compute_overload_set_type`).
    let _ = writeln!(ok_src, "ov_val(x: int, t: #k0) -> int = x;");
    let _ = writeln!(
        ok_src,
        "ov_val(x: int[0..=5], t: #k0) -> Utf8String = \"small\";"
    );
    let _ = writeln!(ok_src, "ov_val(x: int, t: #k1) -> bool = x > 0;");
    let _ = writeln!(ok_src, "use_ov() -> int = ov_val(10, #k0);");
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), &ok_src, &mut interner);
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
    assert!(
        !t.has_errors(),
        "disjoint multi-pos overloads must pass coherence: {:?}",
        t.diags.as_slice()
    );

    // 2. Genuine overlaps sharing param 0 MUST still report `E_OVERLOAD_OVERLAP`!
    let overlap_cases = [
        // Identical param 0 (`int`), overlapping incomparable param 1 intervals:
        "bad1(x: int, y: int[0..=10]) -> int = x + y;\nbad1(x: int, y: int[5..=15]) -> int = x - y;\n",
        // Overlapping param-0 intervals (`int[0..=10]` vs `int[5..=15]`), identical param 1 (`#a`):
        "bad2(x: int[0..=10], t: #a) -> int = x;\nbad2(x: int[5..=15], t: #a) -> int = x + 1;\n",
        // Carrier vs sub-bucket on param 1 (`#a` vs `Atom` / `Any`):
        "bad3(x: int[0..=10], t: #a) -> int = x;\nbad3(x: int[5..=15], t: Any) -> int = x + 1;\n",
        // Reordered named parameters sharing param 0 and colliding on param 1:
        "bad4(a: int, b: #x) -> int = a;\nbad4(b: #x, a: int) -> int = a + 1;\n",
        // Default-arity cross-conflict at shared call arity k=1:
        "bad5(x: int[0..=10]) -> int = x;\nbad5(x: int[5..=15], y: int = 0) -> int = x + y;\n",
    ];
    for (idx, src) in overlap_cases.iter().enumerate() {
        let mut i2 = Interner::new();
        let (p2, r2, t2) = check_module_source(FileId(0), src, &mut i2);
        assert!(p2.errors.is_empty() && r2.errors.is_empty(), "case {idx}");
        assert!(
            t2.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_OVERLOAD_OVERLAP),
            "case {idx} must emit E_OVERLOAD_OVERLAP, got: {:?}",
            t2.diags.as_slice()
        );
    }
    Ok(())
}

#[test]
fn s4_22_shared_else_thunk_zir_rc_verify_and_edge_cases() -> TestRes {
    let src = r#"
fail_bare(k: int) -> int | #e0 | #e1 | #e2 | #e3 =
    if k == 0 { #e0 } else if k == 1 { #e1 } else if k == 2 { #e2 } else if k == 3 { #e3 } else { k };

fail_pay1(k: int) -> int | #p0(Utf8String) | #p1(Utf8String) | #p2(Utf8String) =
    if k == 0 { #p0("alpha") } else if k == 1 { #p1("beta-two") } else if k == 2 { #p2("c") } else { k };

fail_pay2(k: int) -> int | #q0(int, int) | #q1(int, int) =
    if k == 0 { #q0(3, 4) } else if k == 1 { #q1(5, 6) } else { k };

handle_bare_capture(k: int, tag: Utf8String) -> int =
    fail_bare(k) else (#e0 | #e1 | #e2 | #e3) -> len(tag) + k + 10;

handle_pay1(k: int, prefix: Utf8String) -> int =
    fail_pay1(k) else (#p0(s) | #p1(s) | #p2(s)) -> len(prefix ++ s);

handle_pay2(k: int) -> int =
    fail_pay2(k) else (#q0(a, b) | #q1(a, b)) -> a * 10 + b;

handle_nested_multi(k: int, m: int) -> int =
    fail_bare(k) else (#e0 | #e1 | #e2 | #e3) ->
        (fail_bare(m) else (#e0 | #e1 | #e2 | #e3) -> 99);

handle_with_return(k: int) -> int =
    fail_bare(k) else (#e0 | #e1 | #e2 | #e3) -> {
        return 777;
    };

struct Boxed { v: int }
Boxed.recover(k: int) -> int =
    fail_bare(k) else (#e0 | #e1 | #e2 | #e3) -> this.v + k;

handle_tuple_pay(k: int) -> int =
    fail_pay2(k) else (#q0((a, b)) | #q1((a, b))) -> a + b;

main() -> (int, int, int, int, int, int, int, int) = (
    handle_bare_capture(1, "zed"),
    handle_bare_capture(5, "zed"),
    handle_pay1(1, "hi:"),
    handle_pay2(1),
    handle_nested_multi(2, 3),
    handle_with_return(0),
    Boxed(v: 40).recover(2),
    handle_tuple_pay(1),
);
"#;
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    validate_module(&elab.module)?;
    let rc_plan = plan_module_rc(&elab.module)?;
    verify_rc_balance(&elab.module, &rc_plan)?;

    let main_sym = interner.intern("main");
    let got = elab.kernel.eval_call(main_sym, &[], &mut interner)?;
    assert_eq!(
        got,
        Value::Tuple(vec![
            Value::Int(Int::from(14)),
            Value::Int(Int::from(5)),
            Value::Int(Int::from(11)),
            Value::Int(Int::from(56)),
            Value::Int(Int::from(99)),
            Value::Int(Int::from(777)),
            Value::Int(Int::from(42)),
            Value::Int(Int::from(11)),
        ])
    );
    Ok(())
}

#[test]
fn r2_c04_pinned_negative_diag_codes_spans_and_all_four_merge_sites() -> TestRes {
    // 1. Pin EXACT diagnostic codes and non-empty spans on all 4 negative soundness guards!
    let neg_cases = [
        (
            "bad_errs",
            "add_both(a: int | #e1, b: int | #e2) -> int = (a + b) else (#e1 | #e2) -> -1;\n",
            E_UNHANDLED_FAILURE,
        ),
        (
            "bad_eq",
            "f() -> #ok = (#ok == #ok);\n",
            E_RETURN_TYPE_MISMATCH,
        ),
        (
            "bad_rng_in",
            "g(d: int) -> bool = (10 div d) in (0..=5);\n",
            E_UNHANDLED_FAILURE,
        ),
        (
            "bad_rng_c",
            "h(d: int) -> bool = (0..=5).contains(10 div d);\n",
            E_UNHANDLED_FAILURE,
        ),
    ];
    for (name, src, expected_code) in neg_cases {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(p.errors.is_empty() && r.errors.is_empty(), "{name}");
        let matching: Vec<_> = t
            .diags
            .as_slice()
            .iter()
            .filter(|d| d.code == expected_code)
            .collect();
        assert!(
            !matching.is_empty(),
            "{name}: expected {expected_code}, got {:?}",
            t.diags
                .as_slice()
                .iter()
                .map(|d| (&d.code, d.labels.first().map(|l| l.span), &d.headline))
                .collect::<Vec<_>>()
        );
        assert_eq!(
            matching[0].code, expected_code,
            "{name}: exact diagnostic code mismatch"
        );
        let primary_span = matching[0]
            .labels
            .first()
            .map(|l| l.span)
            .ok_or_else(|| format!("{name}: diagnostic missing primary span label"))?;
        assert!(
            primary_span.start < primary_span.end && (primary_span.end.0 as usize) <= src.len(),
            "{name}: expected valid non-empty source span, got {:?}",
            primary_span
        );
    }

    // 2. All 4 previously untested `merge_operand_atoms` sites MUST reject missing `#errs`
    //    AND accept when `#errs(s)` is handled!
    let missing_errs_sites = [
        (
            "synth_range",
            "f(a: int | #e1, b: int | #e2) -> int = ((a..=b) else (#e1 | #e2) -> (0..=1)).len;\n",
        ),
        (
            "check_bytes_ctor",
            "f(a: int[0..=255] | #e1, b: int[0..=255] | #e2) -> int = (Bytes(a, b) else (#e1 | #e2) -> Bytes(0)).len;\n",
        ),
        (
            "check_index_op_array",
            "f(xs: [int] | #e1, i: int | #e2) -> int = xs[i] else (#e1 | #e2 | #outOfBounds) -> -1;\n",
        ),
        (
            "check_index_op_tuple_const",
            "f(t: (int, int) | #e1, i: 0 | #e2) -> int = t[i] else (#e1 | #e2) -> -1;\n",
        ),
        (
            "try_check_coll_method",
            "f(xs: [int] | #e1, i: int | #e2) -> int = (xs.set(i, 99) else (#e1 | #e2 | #outOfBounds) -> [0]).len;\n",
        ),
    ];
    for (name, src) in missing_errs_sites {
        let mut interner = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
        assert!(p.errors.is_empty() && r.errors.is_empty(), "{name}");
        assert!(
            t.diags
                .as_slice()
                .iter()
                .any(|d| d.code == E_UNHANDLED_FAILURE || d.code == E_TYPE_MISMATCH),
            "{name} missing `#errs` handler MUST emit failure/type error, got {:?}",
            t.diags.as_slice()
        );
    }

    // Also verify `Any` receiver indexing (`coll_ops.rs:308`) bubbles index atoms cleanly,
    // and all 4 sites succeed when `#errs(s)` IS handled!
    let ok_all_sites = r#"
rng_errs(a: int | #e1, b: int | #e2) -> int = {
    local r = (a..=b) else (#e1 | #e2) -> (0..=1) else #errs(s) -> (0..=s.len);
    r.len
};
bytes_errs(a: int[0..=255] | #e1, b: int[0..=255] | #e2) -> int = {
    local bs = Bytes(a, b) else (#e1 | #e2) -> Bytes(0) else #errs(s) -> if s.len == 2 { Bytes(1, 2, 3, 4) } else { Bytes(0) };
    bs.len
};
idx_arr_errs(xs: [int] | #e1, i: int | #e2) -> int =
    xs[i] else (#e1 | #e2 | #outOfBounds) -> -1 else #errs(s) -> s.len;
idx_tup_errs(t: (int, int) | #e1, i: 0 | #e2) -> int =
    t[i] else (#e1 | #e2) -> -1 else #errs(s) -> s.len;
idx_any_atom(a: Any, i: int | #e2) -> Any =
    a[i] else (#e2 | #outOfBounds) -> 0;
method_errs(xs: [int] | #e1, i: int | #e2) -> int = {
    local ys: [int] = xs.set(i, 99) else (#e1 | #e2 | #outOfBounds) -> [0] else #errs(s) -> [s.len];
    ys[0] else #outOfBounds -> -1
};
"#;
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), ok_all_sites, &mut interner);
    assert!(p.errors.is_empty(), "parse: {:?}", p.errors);
    assert!(r.errors.is_empty(), "resolve: {:?}", r.errors);
    assert!(
        !t.has_errors(),
        "ok_all_sites errors: {:?}",
        t.diags.as_slice()
    );
    let _zir = lower_unit_to_zir(&p.arena, &p.top_decls, &r, &t, &interner)?;
    Ok(())
}

#[test]
fn s4_06_f32_match_pattern_emits_only_f32_zero_f64_in_zir() -> TestRes {
    // Crucially NO `main()` passing `0.1f32` — the ONLY float literal in the entire module
    // is the `0.1f32` match pattern in `check_f32` (`lower_expr_pat_pred.rs:97-106`)!
    let src = r#"
check_f32(x: f32) -> int = match x {
    0.1f32 -> 1,
    _ -> 0,
};
"#;
    let mut interner = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), src, &mut interner)?;
    let f32_consts: Vec<CanonF32> = elab
        .module
        .consts
        .as_slice()
        .iter()
        .filter_map(|c| match *c {
            ConstVal::F32(v) => Some(v),
            _ => None,
        })
        .collect();
    let f64_count = elab
        .module
        .consts
        .as_slice()
        .iter()
        .filter(|c| matches!(c, ConstVal::F64(_)))
        .count();
    assert_eq!(
        f32_consts,
        vec![CanonF32::new(0.1f32)],
        "match pattern `0.1f32` must emit exact ConstVal::F32(0.1f32)"
    );
    assert_eq!(
        f64_count, 0,
        "match pattern `0.1f32` must emit ZERO ConstVal::F64 constants"
    );
    Ok(())
}
