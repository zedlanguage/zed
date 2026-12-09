//! `R6-01b` facet family wiring tests through `check_unit`:
//! `order`, `inexact`/`precision`, `@approx`, `Fixed`/`UFixed`/`Quant`,
//! `layout`, division `algebras`, `linalg`, `::facet` introspection, and
//! user-declared `Facet(E, V)` declarations, lambda evaluation, and flow.

#![forbid(unsafe_code)]

use zed_check::facet::{
    E_FACET_ARG_INVALID, E_FACET_DECL_INVALID, E_FACET_UNCHECKABLE, E_FACET_UNKNOWN,
};
use zed_check::obligations::{E_OBLIGATION_REFUTED, E_OBLIGATION_UNPROVED};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::FileId;

fn codes_in(src: &str, dot_assign: bool) -> Vec<String> {
    let mut interner = Interner::new();
    let cfg = CheckConfig {
        dot_assign,
        ..CheckConfig::default()
    };
    let (_p, _r, typed) = check_module_source_with_config(FileId(0), src, &mut interner, cfg);
    typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

fn codes(src: &str) -> Vec<String> {
    codes_in(src, false)
}

fn has(cs: &[String], code: &str) -> bool {
    cs.iter().any(|c| c == code)
}

fn assert_both(src: &str, expected: &str) {
    for dot in [false, true] {
        let got = codes_in(src, dot);
        assert!(
            has(&got, expected),
            "{src} (dot={dot})\nexpected {expected}, got {got:?}"
        );
    }
}

fn assert_both_clean(src: &str) {
    for dot in [false, true] {
        let got = codes_in(src, dot);
        assert!(got.is_empty(), "{src} (dot={dot})\nunexpected: {got:?}");
    }
}

const PARITY_DECL: &str = "\
type Parity = #even | #odd | #either;
parity: Facet(Parity, int) = Facet(
  kind: #evidence,
  lattice: flat([#even, #odd], top: #either),
  holds: (p, x) -> match p { #even -> x mod 2 == 0, #odd -> x mod 2 == 1, #either -> true },
  transfer: (op, es) -> match (op, es) {
    (#neg, (a,)) -> a,
    (#add, (a, b)) -> if a == #either || b == #either { #either } else if a == b { #even } else { #odd },
    (#sub, (a, b)) -> if a == #either || b == #either { #either } else if a == b { #even } else { #odd },
    (#mul, (a, b)) -> if a == #even || b == #even { #even } else if a == #odd && b == #odd { #odd } else { #either },
    _ -> #either,
  },
);
";

#[test]
fn r6_facet_order_validation_and_join_conflict() {
    for bad in [
        "main() = [1, 2] with order(#bogus);",
        "f(a: [int] with order(#bogus)) -> [int] = a;",
        "main() = [1, 2] with order(#asc, #desc);",
        "main() = [1, 2] with order(123);",
        "main() = [1, 2] with order(\"\");",
    ] {
        assert_both(bad, E_FACET_ARG_INVALID);
    }
    for ok_atom in [
        "#asc",
        "#desc",
        "#strictAsc",
        "#strictDesc",
        "#keypath",
        "#wave",
        "#arrival",
        "#unordered",
        "#insertion",
        "#declared",
        "\"lex\"",
    ] {
        let src = format!("main() -> [int] = [1, 2] with order({ok_atom});");
        assert_both_clean(&src);
    }
    assert_both_clean("main() -> [int] = [1, 2] with order();");
    let conflict = "zc(a: [int] with order(#asc), b: [int] with order(#desc)) -> int = a.zip(b).len() else #assertEmpty -> 0;";
    assert_both(conflict, "E_ORDER_JOIN_CONFLICT");
    let matching = "zc(a: [int] with order(#asc), b: [int] with order(#asc)) -> int = a.zip(b).len() else #assertEmpty -> 0;";
    assert_both_clean(matching);
}

#[test]
fn r6_facet_inexact_precision_and_approx() {
    assert_both(
        "main() -> f64 with inexact(false) = 0.1;",
        "E_PRECISION_LEAK",
    );
    assert_both_clean("main() -> f64 with inexact(false) = 0.5;");
    assert_both_clean("main() -> bool = (0.1)::inexact && !((0.5)::inexact);");
    // Exercise all four `PrecisionLevel` tags in `record_precision_reads`.
    assert_both_clean(
        "type Q = Quant(elem: #fp8_e4m3);\n\
         @approx(relErr: 1e-4)\n\
         g(x: f64[1.0..=2.0]) -> f64 = x * 2.0;\n\
         f(q: Q, a: f64[1.0..=2.0]) -> bool = (0.5)::precision == #exact && (0.1)::precision == #ieee && (g(a))::precision == #approx && q::precision == #quantized;",
    );
    assert_both(
        "@approx(absErr: -1.0)\nf(x: f64[1.0..=2.0]) -> f64 = x * 2.0;",
        "E_APPROX_NEGATIVE_TOLERANCE",
    );
    assert_both(
        "@approx(relErr: 1e-4)\nf(x: f64[1.0..=2.0]) -> f64 with precision(#ieee) = x * 2.0;",
        "E_APPROX_STRICT_CONFLICT",
    );
    assert_both_clean("@approx(relErr: 1e-4)\nf(x: f64[1.0..=2.0]) -> f64 = x * 2.0;");
}

#[test]
fn r6_facet_fixed_quant_layout_algebras_linalg() {
    assert_both(
        "type Bad = Fixed(intBits: 1);\nmain() -> int = 0;",
        "E_QUANT_INVALID_SPEC",
    );
    assert_both(
        "type A = Fixed(intBits: 1, fracBits: 15);\nadd(a: A, b: A) -> A = a + b;",
        "E_FIXED_OVERFLOW",
    );
    assert_both_clean(
        "type A = Fixed(intBits: 1, fracBits: 15);\n\
         type U = UFixed(intBits: 4, fracBits: 4);\n\
         type Acc = Fixed(intBits: 9, fracBits: 23);\n\
         mul(a: A, b: A) -> Acc = a * b;\n\
         id(u: U) -> U = u;",
    );
    assert_both(
        "type I4 = Quant(elem: #i4);\nf(a: I4, b: I4) -> I4 = a + b;",
        "E_QUANT_STORAGE_ONLY",
    );
    assert_both(
        "type S = Quant(elem: #fp8_e4m3);\ntype C = Quant(elem: #fp8_e4m3fnuz);\nmix(a: S, b: C) -> S = a + b;",
        "E_QUANT_FORMAT_MISMATCH",
    );
    assert_both(
        "type BadQ = Quant(elem: #i8, rounding: #bogus);\nmain() -> int = 0;",
        "E_QUANT_INVALID_SPEC",
    );
    assert_both_clean(
        "type Fp8 = Quant(elem: #fp8_e4m3);\ndeq(a: Fp8, b: Fp8) -> f32 = f32(a) + f32(b);",
    );
    assert_both(
        "type Grid = [f64; r: 2, c: 3] with layout(r, r);\nmain() -> int = 0;",
        "E_LAYOUT_INVALID_AXIS",
    );
    assert_both_clean("type Grid = [f64; r: 2, c: 3] with layout(r, c);\nmain() -> int = 0;");
    assert_both(
        "f(v: f64 with units(\"V\"), i: f64 with units(\"A\")) = complex(v, i);",
        "E_ALG_UNIT_MISMATCH",
    );
    assert_both(
        "f(a: [f64; 2, 3], b: [f64; 2, 4]) = matmul(a, b);",
        "E_TENSOR_SHAPE_MISMATCH",
    );
}

#[test]
fn r6_facet_introspection_and_unknown_reads() {
    assert_both_clean("main() -> Utf8String = (1.0 with units(\"km/h\"))::units;");
    assert_both(
        "f(x: f64) -> Utf8String = x::units;",
        "E_UNIT_CONVERSION_REJECTED",
    );
    assert_both(
        "main() = (1 with units(\"m\"))::imaginary;",
        E_FACET_UNKNOWN,
    );
    assert_both("f(x: int with imaginary(#ok)) -> int = x;", E_FACET_UNKNOWN);
    assert_both("f(x: int) -> int = x without imaginary;", E_FACET_UNKNOWN);
    // Builtin structural `::` reads are not rejected as unknown facets.
    let got = codes("f(x: int[0..=10]) -> int = x::min;");
    assert!(!has(&got, E_FACET_UNKNOWN), "{got:?}");
}

#[test]
fn r6_facet_user_evidence_semantic_and_hint_flow() {
    let ok_ev = format!(
        "{PARITY_DECL}\n\
         half(x: int with parity(#even)) -> int = x div 2;\n\
         neg_odd(n: int with parity(#odd)) -> int with parity(#odd) = -n;\n\
         sub_ev(a: int with parity(#odd), b: int with parity(#odd)) -> int with parity(#even) = a - b;\n\
         br(c: bool, n: int with parity(#odd)) -> int with parity(#even) = if c {{ n + n }} else {{ 4 }};\n\
         mt(k: int, n: int with parity(#odd)) -> int with parity(#even) = match k {{ 0 -> n + n, _ -> 2 }};\n\
         blk(n: int with parity(#odd)) -> int with parity(#even) = {{ local t = (n with order(#asc)) without order; @inline (t + n) }};\n\
         check_named(a: int with parity(#even)) -> int = half(x: a);\n\
         seven = 7 with parity(#odd);\n\
         is_odd(p: Parity) -> bool = p == #odd;\n\
         main() -> int = if is_odd(seven::parity) {{ check_named(br(true, neg_odd(seven))) + sub_ev(seven, 3) + mt(0, seven) + blk(seven) }} else {{ 0 }};"
    );
    assert!(codes(&ok_ev).is_empty(), "{:?}", codes(&ok_ev));

    let bad_lit = format!("{PARITY_DECL}\nx = 8 with parity(#odd);");
    assert_both(&bad_lit, E_OBLIGATION_REFUTED);
    let bad_neg_lit = format!("{PARITY_DECL}\nx = -8 with parity(#odd);");
    assert_both(&bad_neg_lit, E_OBLIGATION_REFUTED);
    let bad_unproved = format!("{PARITY_DECL}\nfive() -> int with parity(#even) = 2 + 3;");
    assert_both(&bad_unproved, E_OBLIGATION_UNPROVED);
    let bad_arg = format!("{PARITY_DECL}\nx = 1 with parity(#bogus);");
    assert_both(&bad_arg, E_FACET_ARG_INVALID);
    let bad_arity = format!("{PARITY_DECL}\nx = 1 with parity(#even, #odd);");
    assert_both(&bad_arity, E_FACET_ARG_INVALID);

    // `#semantic` attaches to unknown values, propagates, and rejects contradiction.
    let sem = "\
type Color = #red | #blue | #any;
color: Facet(Color, int) = Facet(
  kind: #semantic,
  lattice: flat([#red, #blue], top: #any),
);
mk(x: int) -> int with color(#red) = x with color(#red);
ok(x: int) -> int = { local c: int with color(#red) = x; c };
read_c(x: int) -> Color = (mk(x))::color;
bad(x: int with color(#blue)) -> int = x with color(#red);
";
    assert!(has(&codes(sem), E_OBLIGATION_UNPROVED));

    // `#hint` carries no obligation but still answers `::` reads.
    let hint = "\
type Hint = #hot | #cold | #any;
temp: Facet(Hint, int) = Facet(
  kind: #hint,
  lattice: flat([#hot, #cold], top: #any),
);
x = 1 with temp(#hot);
main() -> bool = x::temp == #hot;
";
    assert_both_clean(hint);
}

#[test]
fn r6_facet_user_decl_errors_and_evaluator_features() {
    // Rich valid declaration covering `evalUnary`, `evalBinary`, block bindings,
    // `or`/int/bool patterns, guards, comparisons, `!`, `&&`, `||`, `div`, `mod`, `_` digits.
    let rich = "\
type Sign = #zero | #nz | #any;
sign: Facet(Sign, int) = Facet(
  kind: #evidence,
  lattice: flat([#zero, #nz], top: #any),
  holds: (s, x) -> {
    z = x == 0 && !(x != 0);
    nz = x < 0 || x > 0 || !(x <= 0 && x >= 0);
    match (s, z) {
      (#zero, true) -> true,
      (#nz, false) where false -> false,
      (#nz, false) where nz -> true,
      (#any, _) -> true,
      _ -> false,
    }
  },
  evalUnary: (op, x) -> match op { #neg -> -x, #abs -> if x < 0 { -x } else { x }, _ -> 1 div 0 },
  evalBinary: (op, x, y) -> match op {
    #add -> x + y,
    #sub -> x - y,
    #mul -> x * y,
    #div -> x div y,
    #mod -> x mod y,
    _ -> 1 mod 0,
  },
  transfer: (op, es) -> match (op, es) {
    ((#neg | #abs), (a,)) -> a,
    ((#mul, (#zero, _)) | (#mul, (_, #zero))) -> #zero,
    (#add, (#zero, b)) -> b,
    (#add, (a, #zero)) -> a,
    _ -> #any,
  },
);
ok = 1_000 with sign(#nz);
zero = 0 with sign(#zero);
main() -> int = ok + zero;
";
    assert!(codes(rich).is_empty(), "{:?}", codes(rich));

    // Invalid declarations covering `user_facets.rs`, `user_spec.rs`, and `user_eval.rs` error paths.
    let decl_bad: [(&str, &str); 20] = [
        ("f: Facet(int, int) = 1;", E_FACET_DECL_INVALID),
        (
            "f: Facet(int, int) = Other(kind: #hint);",
            E_FACET_DECL_INVALID,
        ),
        ("f: Facet(int, int) = Facet(#hint);", E_FACET_DECL_INVALID),
        (
            "f: Facet(int, int) = Facet(bogus: 1);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, kind: #hint);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(lattice: flat([#a], top: #t));",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #nope, lattice: flat([#a], top: #t));",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: 1);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a, #a], top: #t));",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), show: (x) -> x);",
            E_FACET_UNCHECKABLE,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #evidence, lattice: flat([#a], top: #t));",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, f64) = Facet(kind: #evidence, lattice: flat([#a], top: #t), holds: (e, x) -> true);",
            E_FACET_UNCHECKABLE,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: 1);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: (op) -> #t);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: (op, es) -> #notInLattice);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: (op, es) -> unbound);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #evidence, lattice: flat([#a], top: #t), holds: (e, x) -> 1);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), evalUnary: (op, x) -> true);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: (op, es) -> if 1 { #t } else { #t });",
            E_FACET_DECL_INVALID,
        ),
    ];
    for (src, expected) in decl_bad {
        let got = codes(src);
        assert!(
            has(&got, expected),
            "{src}\nexpected {expected}, got {got:?}"
        );
    }
}

#[test]
fn r6_facet_user_spec_and_flow_edges() {
    // `user_spec.rs` error paths: law violation (formats `IntV`), failing `holds`, failing `evalUnary`.
    let spec_bad = [
        (
            "type P = #even | #odd | #any;\n\
             p: Facet(P, int) = Facet(\n\
               kind: #evidence,\n\
               lattice: flat([#even, #odd], top: #any),\n\
               holds: (e, x) -> match e { #even -> x mod 2 == 0, #odd -> x mod 2 == 1, #any -> true },\n\
               transfer: (op, es) -> match (op, es) { (#add, (#odd, #odd)) -> #odd, _ -> #any },\n\
             );",
            "E_FACET_LAW_VIOLATION",
        ),
        (
            "f: Facet(int, int) = Facet(kind: #evidence, lattice: flat([#a], top: #t), holds: (e, x) -> unbound);",
            E_FACET_DECL_INVALID,
        ),
        (
            "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), evalUnary: (op, x) -> unbound);",
            E_FACET_DECL_INVALID,
        ),
    ];
    for (src, expected) in spec_bad {
        let got = codes(src);
        assert!(
            has(&got, expected),
            "{src}\nexpected {expected}, got {got:?}"
        );
    }
    // `user_flow.rs` transfer ops (`div`, `mod`, `&&`, `||`, `!`, `<`, negated literal,
    // multi-target bind, tuple, `#semantic` literal read).
    let flow_ops = format!(
        "{PARITY_DECL}\n\
         type C = #r | #any;\n\
         col: Facet(C, int) = Facet(kind: #semantic, lattice: flat([#r], top: #any));\n\
         ops(n: int with parity(#odd), b: bool) -> (Parity, Parity, Parity, Parity, Parity, Parity, C) = {{\n\
           local (p, q) = (n, 2);\n\
           ((-7)::parity, (p div q)::parity, (p mod 2)::parity, (!b)::parity, (b && b || b)::parity, (p < q)::parity, 1::col)\n\
         }};"
    );
    assert!(codes(&flow_ops).is_empty(), "{:?}", codes(&flow_ops));
}

#[test]
fn r6_facet_user_eval_edge_error_paths() {
    let base = "f: Facet(int, int) = Facet(kind: #hint, lattice: flat([#a], top: #t), transfer: (op, es) -> ";
    let cases = [
        "if true { #t });",
        "-true);",
        "true + 1);",
        "match op { #nope -> #t });",
        "match op { x where 1 -> #t });",
        "{ emit 1; #t });",
        "{ (a, b) = (1, 2); #t });",
        "{ a = unbound; #t });",
        "match es { (1, 2, 3) -> #t, (1,) -> #t, \"s\" -> #t, _ -> #t });",
        "999999999999999999999999999999);",
        "[1, 2]);",
        "match 1 { 2 -> #t, -1 -> #t, true -> #t, _ -> #t });",
    ];
    for body in cases {
        let src = format!("{base}{body}");
        let got = codes(&src);
        if body.contains("match 1") {
            assert!(!has(&got, E_FACET_DECL_INVALID), "{src}\n{got:?}");
        } else {
            assert!(
                has(&got, E_FACET_DECL_INVALID),
                "{src}\nexpected {E_FACET_DECL_INVALID}, got {got:?}"
            );
        }
    }
}

#[test]
fn r6_facet_families_kernel_elab_erases_user_facet_decl() {
    let src = "\
parity: Facet(#even | #odd | #unknown, int) = Facet(
  kind: #hint,
  lattice: flat([#even, #odd], top: #unknown),
  transfer: (op, es) -> #unknown
);
main() -> int = 7 with parity(#odd);
";
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::default());
    assert!(typed.diags.is_empty(), "{:?}", typed.diags.as_slice());
    assert!(
        zed_check::elab::lower_unit_to_kernel(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            &typed,
            &interner,
        )
        .is_ok()
    );
}
