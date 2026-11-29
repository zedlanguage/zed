//! Unit tests of the polynomial normal form: each rule with its expected output.

use std::sync::Arc;

use num_bigint::BigInt;

use super::*;
use crate::term::build::{let_, lit, prim, var};

/// `s` read as a term: `+ - * / ^`, unary `-`, parentheses, integer literals, names, and
/// `f(...)` as an application of an unknown function (an atom).
fn t(s: &str) -> Term {
    let toks: Vec<String> = {
        let mut v = Vec::new();
        let cs: Vec<char> = s.chars().collect();
        let mut i = 0;
        while i < cs.len() {
            let c = cs[i];
            if c.is_whitespace() {
                i += 1;
            } else if c.is_alphanumeric() || c == '_' {
                let from = i;
                while i < cs.len() && (cs[i].is_alphanumeric() || cs[i] == '_') {
                    i += 1;
                }
                v.push(cs[from..i].iter().collect());
            } else {
                v.push(c.to_string());
                i += 1;
            }
        }
        v
    };
    let mut at = 0;
    let e = expr(&toks, &mut at, 0);
    assert_eq!(at, toks.len(), "all of `{s}` read");
    e
}

fn expr(toks: &[String], at: &mut usize, min: u8) -> Term {
    let mut l = atom(toks, at);
    while let Some(op) = toks.get(*at) {
        let (p, prec, right) = match op.as_str() {
            "+" => (Prim::Add, 1, false),
            "-" => (Prim::Sub, 1, false),
            "*" => (Prim::Mul, 2, false),
            "/" => (Prim::Div, 2, false),
            "^" => (Prim::Pow, 4, true),
            _ => break,
        };
        if prec < min {
            break;
        }
        *at += 1;
        let r = expr(toks, at, if right { prec } else { prec + 1 });
        l = prim(p, vec![l, r]);
    }
    l
}

fn atom(toks: &[String], at: &mut usize) -> Term {
    let tok = &toks[*at];
    *at += 1;
    match tok.as_str() {
        "(" => {
            let e = expr(toks, at, 0);
            assert_eq!(toks[*at], ")");
            *at += 1;
            e
        }
        "-" => prim(Prim::Neg, vec![expr(toks, at, 3)]),
        _ if tok.chars().all(|c| c.is_ascii_digit()) => match tok.parse::<i64>() {
            Ok(n) => lit(n),
            Err(_) => Term::Lit(Value::Big(Arc::new(crate::Rat::int(
                tok.parse::<BigInt>().expect("digits"),
            )))),
        },
        _ if toks.get(*at).map(String::as_str) == Some("(") => {
            *at += 1;
            let mut args = Vec::new();
            while toks[*at] != ")" {
                args.push(expr(toks, at, 0));
                if toks[*at] == "," {
                    *at += 1;
                }
            }
            *at += 1;
            crate::term::build::app(var(tok), args)
        }
        _ => var(tok),
    }
}

fn nf(s: &str, binders: &[&str]) -> String {
    normal_form(&t(s), binders, Carrier::Int).expect("not refused")
}

fn verdict(l: &str, r: &str, binders: &[&str], c: Carrier) -> Verdict {
    decide(&t(l), &t(r), binders, c).verdict
}

#[test]
fn products_of_sums_are_expanded() {
    assert_eq!(nf("(x + y) * (x - y)", &["x", "y"]), "x ^ 2 - y ^ 2");
    assert_eq!(
        nf("(x + y) * (x + y)", &["x", "y"]),
        "x ^ 2 + 2 * x * y + y ^ 2"
    );
    assert_eq!(
        nf("(a + b) * (c + d)", &["a", "b", "c", "d"]),
        "a * c + a * d + b * c + b * d"
    );
}

#[test]
fn a_literal_power_is_a_monomial() {
    assert_eq!(nf("x ^ 3", &["x"]), "x ^ 3");
    assert_eq!(nf("(2 * x) ^ 3", &["x"]), "8 * x ^ 3");
    assert_eq!(nf("(x + 1) ^ 3", &["x"]), "x ^ 3 + 3 * x ^ 2 + 3 * x + 1");
    assert_eq!(nf("x ^ 0", &["x"]), "1");
    assert_eq!(nf("(x ^ 9) ^ 0", &["x"]), "1");
    assert_eq!(nf("(x * y) ^ 2 * x", &["x", "y"]), "x ^ 3 * y ^ 2");
}

#[test]
fn like_monomials_are_merged() {
    assert_eq!(nf("x * y + y * x - 2 * x * y", &["x", "y"]), "0");
    assert_eq!(nf("x + x + x", &["x"]), "3 * x");
    assert_eq!(nf("-(x - y) + x", &["x", "y"]), "y");
}

#[test]
fn other_terms_are_atoms() {
    // An unknown name, a call and a power with a non-literal exponent are each a variable.
    assert_eq!(nf("f(x) * f(x) + z", &["x"]), "f(x) ^ 2 + z");
    assert_eq!(nf("x ^ n * x ^ n", &["x"]), "(x^n) ^ 2");
}

#[test]
fn a_let_is_read_through() {
    let e = let_("s", t("x + y"), t("s * s"));
    assert_eq!(
        normal_form(&e, &["x", "y"], Carrier::Int).expect("not refused"),
        "x ^ 2 + 2 * x * y + y ^ 2"
    );
    // A let whose value is not used is not reached.
    let e = let_("u", t("(a+b)*(c+d)*(e+f)*(g+h)"), t("x"));
    assert_eq!(
        normal_form(&e, &["x"], Carrier::Int).expect("not refused"),
        "x"
    );
}

#[test]
fn rational_coefficients_at_rat() {
    let half = t("x / 2 + x / 2");
    assert_eq!(normal_form(&half, &["x"], Carrier::Rat).expect("ok"), "x");
    assert_eq!(
        normal_form(&t("(x + 1) / 3"), &["x"], Carrier::Rat).expect("ok"),
        "1/3 * x + 1/3"
    );
    // At `int`, `/` is no ring operation: the quotient is an atom.
    assert_eq!(
        normal_form(&t("x / 2 + x / 2"), &["x"], Carrier::Int).expect("ok"),
        "2 * (x / 2)"
    );
    // A divisor that is not a literal, or zero, gives an atom.
    assert_eq!(
        normal_form(&t("x / y"), &["x", "y"], Carrier::Rat).expect("ok"),
        "(x / y)"
    );
    assert_eq!(
        normal_form(&t("x / 0"), &["x"], Carrier::Rat).expect("ok"),
        "(x / 0)"
    );
}

#[test]
fn the_row_identities_are_proved() {
    let xy = &["x", "y"];
    assert_eq!(
        verdict("(x + y) * (x - y)", "x * x - y * y", xy, Carrier::Int),
        Verdict::Proved
    );
    assert_eq!(
        verdict(
            "(a + b) * (c + d) * (e + f)",
            "a*c*e + a*c*f + a*d*e + a*d*f + b*c*e + b*c*f + b*d*e + b*d*f",
            &["a", "b", "c", "d", "e", "f"],
            Carrier::Int
        ),
        Verdict::Proved
    );
    let d = decide(
        &t("(1 + x + x ^ 2 + x ^ 3) ^ 2"),
        &t("(1 + x) ^ 2 * (1 + x ^ 2) ^ 2"),
        &["x"],
        Carrier::Int,
    );
    assert_eq!(d.verdict, Verdict::Proved);
    assert_eq!(d.terms, Some([7, 7]));
    assert_eq!(d.degree, Some(6));
}

#[test]
fn a_false_identity_is_refuted_with_small_values() {
    let d = decide(
        &t("(x + y) * (x + y)"),
        &t("x * x + y * y"),
        &["x", "y"],
        Carrier::Int,
    );
    let Verdict::Refuted(p) = d.verdict else {
        panic!("not refuted: {:?}", d.verdict)
    };
    assert_eq!(p.to_string(), "x = 1, y = 1");
    // A difference of a constant: the first value of each binder.
    let Verdict::Refuted(p) = verdict("x + 1", "x", &["x"], Carrier::Int) else {
        panic!()
    };
    assert_eq!(p.to_string(), "x = 0");
    // `x * (x - 1) * (x + 1) * (x - 2)` is zero at 0, 1, -1 and 2.
    let Verdict::Refuted(p) = verdict("x * (x - 1) * (x + 1) * (x - 2)", "0", &["x"], Carrier::Int)
    else {
        panic!()
    };
    assert_eq!(p.to_string(), "x = -2");
}

#[test]
fn a_ring_or_an_atom_is_never_refuted() {
    // Holds mod 2, so it is no theorem's counterexample at a ring.
    assert_eq!(
        verdict(
            "(x + y) * (x + y)",
            "x * x + y * y",
            &["x", "y"],
            Carrier::Ring
        ),
        Verdict::Differs
    );
    // `f(x)` may be anything.
    assert_eq!(
        verdict("f(x) + 1", "f(x)", &["x"], Carrier::Int),
        Verdict::Differs
    );
    // But equal atoms cancel.
    assert_eq!(
        verdict(
            "(f(x) + 1) ^ 2",
            "f(x) ^ 2 + 2 * f(x) + 1",
            &["x"],
            Carrier::Ring
        ),
        Verdict::Proved
    );
}

#[test]
fn refused_shapes() {
    // Four sums over more than one name: cheap to expand, so proved, and a false one refuted.
    let lhs = "(a + b) * (c + d) * (e + f) * (g + h)";
    let names = &["a", "b", "c", "d", "e", "f", "g", "h"];
    let mut rhs = Vec::new();
    for x in ["a", "b"] {
        for y in ["c", "d"] {
            for z in ["e", "f"] {
                for w in ["g", "h"] {
                    rhs.push(format!("{x}*{y}*{z}*{w}"));
                }
            }
        }
    }
    let rhs = rhs.join(" + ");
    assert_eq!(verdict(lhs, &rhs, names, Carrier::Int), Verdict::Proved);
    let wrong = format!("{rhs} + 1");
    assert!(matches!(
        verdict(lhs, &wrong, names, Carrier::Int),
        Verdict::Refuted(_)
    ));
    // Each side here and below is a sum, not a product of powers, so the expansion decides,
    // not `Identity::factored`. Powers of sums of many names, and of a product of three sums.
    let names5 = &["a", "b", "c", "d", "f"];
    for (l, r, n) in [
        (
            "(x + y) ^ 4",
            "x^4 + 4*x^3*y + 6*x^2*y^2 + 4*x*y^3 + y^4",
            &["x", "y"][..],
        ),
        (
            "(a + b + c + d + f) ^ 4 - f ^ 4",
            "(f + d + c + b + a) ^ 4 - f ^ 4",
            &names5[..],
        ),
        (
            "(a + b + c + d + f) ^ 3 - a",
            "(f + d + c + b + a) ^ 3 - a",
            &names5[..],
        ),
        (
            "((a + b) * (c + d)) ^ 9 - a",
            "(a * c + a * d + b * c + b * d) ^ 9 - a",
            &names5[..4],
        ),
        (
            "((a + b) * (c + d) * (f + a)) ^ 2 - a",
            "((a + b) * (c + d) * (a + f)) ^ 2 - a",
            &names5[..],
        ),
        (
            "(1 + x) ^ 40 - x",
            "(1 + x) ^ 20 * (1 + x) ^ 20 - x",
            &["x"][..],
        ),
    ] {
        let d = decide(&t(l), &t(r), n, Carrier::Int);
        assert_eq!(d.verdict, Verdict::Proved, "{l}");
        assert!(d.work <= LIMIT, "{l}");
    }
    // A product past the limit, refused before it runs: `(1 + x) ^ 256 * (1 + y) ^ 256` is
    // 65536 terms of up to 512 bits, each of which the third power's 257 terms multiply.
    let xyz = &["x", "y", "z"];
    let past = "(1 + x) ^ 256 * (1 + y) ^ 256 * (1 + z) ^ 256 - x";
    let d = decide(
        &t(past),
        &t("(1 + z) ^ 256 * (1 + y) ^ 256 * (1 + x) ^ 256 - x"),
        xyz,
        Carrier::Int,
    );
    let Verdict::Refused(r) = d.verdict else {
        panic!("not refused")
    };
    let Refused::Work(work) = r.why else {
        panic!("{:?}", r.why)
    };
    assert_eq!(
        r.product,
        "((((1 + x)^256) * ((1 + y)^256)) * ((1 + z)^256))"
    );
    assert_eq!(r.agreed.len(), 2);
    // The prediction is the work spent and the refused product's charge, which alone passes
    // the limit; the work spent stays below it.
    assert!(d.work <= LIMIT && work - d.work > LIMIT);
    let m = r.message("law three(x: int, y: int, z: int) = …");
    let ms = (work / LIMIT * LIMIT_MS).ceil();
    assert!(
        m.starts_with(&format!(
            "Cannot expand `{}`: expanding the law takes at least {ms:.0} ms, more than 250 ms.\n  note: the time is predicted from the sizes of the sums and products: at least {work:.0} units of work, against a limit of 17500000 units measured as 250 ms on one machine, so that every machine refuses the same laws.",
            r.product
        )),
        "{m}"
    );
    assert!(m.contains("note: the two sides agree at every point tried"));
    assert!(m.ends_with("Try `law three(x: int, y: int, z: int) = … proof { … }` instead."));
    // A false identity of that shape is refuted at a point.
    assert!(matches!(
        verdict(
            past,
            "(1 + z) ^ 256 * (1 + y) ^ 256 * (1 + x) ^ 256 - y",
            xyz,
            Carrier::Int
        ),
        Verdict::Refuted(_)
    ));
    // A power whose cost grows with its exponent's value is proved while its predicted time is
    // below the limit: past the A98 rule's limit of exponent 70 on two names.
    let xy = &["x", "y"];
    let d = decide(
        &t("(x + y) ^ 1000 - x"),
        &t("(y + x) ^ 500 * (x + y) ^ 500 - x"),
        xy,
        Carrier::Int,
    );
    assert_eq!(d.verdict, Verdict::Proved);
    assert!(!d.factored);
    // The smallest laws cost little: two sums of two one-word terms on each side.
    let d = decide(&t("a + c"), &t("c + a"), &["a", "c"], Carrier::Int);
    assert_eq!((d.verdict, d.size, d.work), (Verdict::Proved, 6, 8.8));
    let d = decide(&t("x"), &t("x"), &["x"], Carrier::Int);
    assert_eq!((d.verdict, d.size, d.work), (Verdict::Proved, 2, 0.0));
    // An exponent past u64::MAX on a name, in a sum (alone it is a factor: `products_of_powers`).
    let Verdict::Refused(r) = verdict(
        "x ^ 18446744073709551616 - x",
        "x ^ 18446744073709551616 - x",
        &["x"],
        Carrier::Int,
    ) else {
        panic!()
    };
    assert_eq!(r.why, Refused::Exponent);
    // But not on 1 or -1.
    assert_eq!(
        verdict("(-1) ^ 18446744073709551617", "-1", &[], Carrier::Int),
        Verdict::Proved
    );
}

#[test]
fn products_of_powers() {
    let xy = &["x", "y"];
    // Products of powers of the same factors, each factor expanded once, the sides never.
    for (l, r, c) in [
        (
            "(1 + x) ^ 1048576",
            "(1 + x) ^ 524288 * (x + 1) ^ 524288",
            Carrier::Int,
        ),
        // Exponents past u64::MAX, which the expansion refuses.
        (
            "(x + y) ^ 18446744073709551616",
            "(y + x) ^ 18446744073709551616",
            Carrier::Int,
        ),
        (
            "x ^ 18446744073709551616",
            "x ^ 18446744073709551616",
            Carrier::Int,
        ),
        // Powers of products and of powers.
        ("((x + y) ^ 3 * x) ^ 2", "x ^ 2 * (y + x) ^ 6", Carrier::Int),
        // Signs: `y - x` is -1 times `x - y`.
        (
            "(x - y) ^ 1000001 * (y - x)",
            "-((y - x) ^ 1000002)",
            Carrier::Int,
        ),
        (
            "(-1) ^ 18446744073709551617 * (1 + x) ^ 99",
            "-((x + 1) ^ 99)",
            Carrier::Int,
        ),
        // Constants: the content of a factor, and constants that do not cancel.
        ("(2 * x + 2 * y) ^ 3", "8 * (x + y) ^ 3", Carrier::Int),
        ("(x / 2 + y / 2) ^ 4", "(x + y) ^ 4 / 16", Carrier::Rat),
        ("2 ^ 10 * (x + y) ^ 9", "4 ^ 5 * (y + x) ^ 9", Carrier::Ring),
        // A factor of zero.
        ("(x - x) ^ 5 * (x + y) ^ 1000000", "0", Carrier::Int),
    ] {
        let d = decide(&t(l), &t(r), xy, c);
        assert_eq!(d.verdict, Verdict::Proved, "{l} == {r}");
        assert!(d.factored, "{l} == {r}");
        assert_eq!(d.terms, None, "{l} == {r}");
    }
    // A shared value is read once: 60 squarings by `let` are `(x + y) ^ (2 ^ 60)`.
    let mut shared = var("a60");
    for i in (1..=60).rev() {
        let value = if i == 1 {
            t("(x + y) * (y + x)")
        } else {
            let a = format!("a{}", i - 1);
            prim(Prim::Mul, vec![var(&a), var(&a)])
        };
        shared = let_(&format!("a{i}"), value, shared);
    }
    let d = decide(
        &shared,
        &t("(x + y) ^ 1152921504606846976"),
        xy,
        Carrier::Int,
    );
    assert_eq!((d.verdict, d.factored), (Verdict::Proved, true));
    // Different factors are left to the expansion.
    let d = decide(
        &t("(1 + x) ^ 3 * (1 - x) ^ 3"),
        &t("(1 - x ^ 2) ^ 3"),
        xy,
        Carrier::Int,
    );
    assert_eq!(
        (d.verdict, d.factored, d.terms),
        (Verdict::Proved, false, Some([4, 4]))
    );
    // A side that is a sum is one factor at exponent 1: the expansion decides at once.
    let d = decide(
        &t("x * x - y * y"),
        &t("(x - y) * (x + y)"),
        xy,
        Carrier::Int,
    );
    assert_eq!(
        (d.verdict, d.factored, d.terms),
        (Verdict::Proved, false, Some([2, 2]))
    );
    // A factor that holds a product of four sums is expanded once.
    let eight = &["a", "b", "c", "d", "e", "f", "g", "h"];
    let d = decide(
        &t("((a + b) * (c + d) * (e + f) * (g + h) + 1) ^ 2"),
        &t("((h + g) * (f + e) * (d + c) * (b + a) + 1) ^ 2"),
        eight,
        Carrier::Int,
    );
    assert_eq!((d.verdict, d.factored), (Verdict::Proved, true));
    // A factor whose expansion passes the limit leaves the identity to the expansion, which
    // refuses it at the same limit.
    let d = decide(
        &t("((1 + x) ^ 256 * (1 + y) ^ 256 * (1 + z) ^ 256 + 1) ^ 2"),
        &t("((1 + z) ^ 256 * (1 + y) ^ 256 * (1 + x) ^ 256 + 1) ^ 2"),
        &["x", "y", "z"],
        Carrier::Int,
    );
    assert!(!d.factored);
    let Verdict::Refused(r) = d.verdict else {
        panic!("not refused")
    };
    assert!(matches!(r.why, Refused::Work(w) if w > LIMIT));
    // A product of powers of different factors is left to the expansion, which proves it while
    // its predicted time is below the limit.
    let d = decide(
        &t("(1 + x) ^ 200 * (1 - x) ^ 200"),
        &t("(1 - x ^ 2) ^ 200"),
        xy,
        Carrier::Int,
    );
    assert_eq!((d.verdict, d.factored), (Verdict::Proved, false));
    // Exponents that multiply past `2^128` are left to the expansion, which refuses them.
    let Verdict::Refused(r) = verdict(
        "((x + y) ^ 18446744073709551616) ^ 18446744073709551616",
        "((y + x) ^ 18446744073709551616) ^ 18446744073709551616",
        xy,
        Carrier::Int,
    ) else {
        panic!()
    };
    assert_eq!(r.why, Refused::Exponent);
    // A false identity of any size is refuted at a point first.
    for (l, r) in [
        ("(1 + x) ^ 1048576", "(1 + x) ^ 524288 * (1 + x) ^ 524289"),
        ("(2 * x + 2) ^ 2", "2 * (x + 1) ^ 2"),
        ("(x - y) ^ 3", "(y - x) ^ 3"),
        (
            "(x + y) ^ 18446744073709551616",
            "(x + y) ^ 18446744073709551617",
        ),
    ] {
        assert!(
            matches!(verdict(l, r, xy, Carrier::Int), Verdict::Refuted(_)),
            "{l} == {r}"
        );
    }
}

#[test]
fn the_points_are_deterministic() {
    let a = || {
        decide(
            &t("(1 + x) ^ 256 * (1 + y) ^ 256 * (1 + z) ^ 256 - x"),
            &t("(1 + z) ^ 256 * (1 + y) ^ 256 * (1 + x) ^ 256 - x"),
            &["x", "y", "z"],
            Carrier::Int,
        )
    };
    let (x, y) = (a(), a());
    assert_eq!(x.verdict, y.verdict);
    let Verdict::Refused(r) = x.verdict else {
        panic!()
    };
    assert_eq!(r.agreed.len(), 2);
    assert_ne!(r.agreed[0], r.agreed[1]);
}

#[test]
fn the_dense_and_sparse_products_agree() {
    // Sums of many terms at every `step`-th index from `base` take the dense product; check it
    // against the sparse one.
    let p = |n: i64, s: i64, base: u128, step: u128| -> Poly<u128> {
        let mut terms: Vec<(u128, BigInt)> = (0..n)
            .map(|i| {
                let c = (i * 7919 + s) % 1009 - 504;
                (base + i as u128 * step, BigInt::from(c) << (i % 70))
            })
            .filter(|(_, c)| !c.is_zero())
            .collect();
        terms.sort_by_key(|(k, _)| *k);
        Poly {
            den: BigInt::one(),
            terms,
        }
    };
    for n in [1, 2, 3, 17, 300] {
        for (base_a, step_a, base_b, step_b) in [(0, 1, 0, 1), (3, 5, 7, 5), (2, 6, 1, 10)] {
            let a = p(n, 3, base_a, step_a);
            let b = p(n + 5, 11, base_b, step_b);
            let sparse = a.sparse_mul(&b, a.squares(&b));
            let plan = a.plan(&b).expect("packed keys");
            if plan.takes_dense {
                assert_eq!(a.dense_mul(&b, plan.slot, plan.step), sparse, "n = {n}");
            }
            // Force the dense product at a slot wide enough, at the common step and at 1.
            let common = if n == 1 { step_b } else { step_a.gcd(&step_b) };
            assert_eq!(a.dense_mul(&b, 8, common), sparse, "n = {n}");
            assert_eq!(a.dense_mul(&b, 8, 1), sparse, "n = {n}");
        }
    }
    let plan = p(300, 3, 0, 1).plan(&p(300, 4, 0, 1)).expect("packed keys");
    assert!(plan.takes_dense);
    // The step is the greatest common divisor of the distances from each side's lowest index.
    let step = |a: Poly<u128>, b: Poly<u128>| a.plan(&b).map(|p| p.step);
    assert_eq!(step(p(300, 3, 3, 5), p(300, 4, 7, 5)), Some(5));
    assert_eq!(step(p(300, 3, 2, 6), p(300, 4, 1, 10)), Some(2));
    assert_eq!(step(p(300, 3, 2, 7), p(300, 4, 1, 1)), Some(1));
}

/// The packed sum of `c` at each of `indices`, denominator 1.
fn packed(indices: &[u128], c: i64) -> Poly<u128> {
    Poly {
        den: BigInt::one(),
        terms: indices.iter().map(|&k| (k, BigInt::from(c))).collect(),
    }
}

#[test]
fn the_choice_of_product_by_shape() {
    // 16 terms at every index, one-word coefficients: the dense product.
    let every: Vec<u128> = (0..16).collect();
    let plan = packed(&every, 3)
        .plan(&packed(&every, -5))
        .expect("packed keys");
    assert!(plan.takes_dense, "{:?}", plan.choice);
    // 16 terms about every 4096 indices: the sparse product, as the span is mostly empty.
    let gaps: Vec<u128> = (0..16).map(|i| 4096 * i + (i * 7) % 13).collect();
    let plan = packed(&gaps, 3)
        .plan(&packed(&gaps, 5))
        .expect("packed keys");
    assert_eq!(plan.step, 1);
    assert!(!plan.takes_dense, "{:?}", plan.choice);
    // A span past every integer's length: the sparse product, and no overflow.
    let far = [0, 1, 1 << 100];
    let plan = packed(&far, 1).plan(&packed(&far, 1)).expect("packed keys");
    assert_eq!(plan.choice.packed, f64::INFINITY);
    assert!(!plan.takes_dense);
    assert_eq!(packed(&far, 1).sparse_mul(&packed(&far, 1), true).len(), 6);
    // One term each: one pair against the fixed cost of the dense product.
    let plan = packed(&[7], 2).plan(&packed(&[9], 3)).expect("packed keys");
    assert!(!plan.takes_dense, "{:?}", plan.choice);
}

#[test]
fn a_square_is_charged_two_of_its_three_transforms() {
    // The transforms of the dense product's charge, besides its fixed and per-slot costs.
    let transforms = |a: &Poly<u128>, b: &Poly<u128>| {
        let plan = a.plan(b).expect("packed keys");
        let span = (a.terms.len() + b.terms.len() - 1) as f64;
        plan.dense - CHOICE_UNIT * (DENSE_COST + SLOT_COST * span)
    };
    // `n` terms at every index, half a word each packed, for the least `n = 1000 * 2^i` whose
    // square `mul` takes by transforms (`squares_by_transform`), so that the test holds with the
    // unit tests' leaf of 48 (1000 terms) and with the measured leaves alike. `-3` has the bits
    // of `3`, so the two products pack alike.
    let n = (0..12)
        .map(|i| 1000usize << i)
        .find(|&n| crate::num::squares_by_transform(n / 2 + 1))
        .expect("a size squared by transforms");
    let every: Vec<u128> = (0..n as u128).collect();
    let (a, b) = (packed(&every, 3), packed(&every, -3));
    let ratio = transforms(&a, &a) / transforms(&a, &b);
    assert!((ratio - SQUARE_SHARE).abs() < 1e-12, "{n} terms: {ratio}");
    assert_eq!(transforms(&a, &a.clone()), transforms(&a, &a));
    // 16 terms pack into 8 words, which num-bigint multiplies, and 200 into 100, which rows
    // multiply: neither is faster for a square.
    for n in [16, 200] {
        let few: Vec<u128> = (0..n).collect();
        let (a, b) = (packed(&few, 3), packed(&few, -3));
        assert_eq!(transforms(&a, &a), transforms(&a, &b), "{n} terms");
    }
}

#[test]
fn mul_cost_at_its_corners() {
    // An empty factor is read as one word, so that no product is free.
    assert_eq!(mul_cost(0, 0), mul_cost(1, 1));
    assert!(mul_cost(0, 0) > 0.0);
    assert_eq!(mul_cost(0, 5), mul_cost(1, 5));
    assert_eq!(mul_cost(3, 1000), mul_cost(1000, 3));
    assert_eq!(mul_cost(1, usize::MAX), f64::INFINITY);
    assert_eq!(mul_cost(usize::MAX / 4 + 1, 1), f64::INFINITY);
    assert!(mul_cost(usize::MAX / 4, usize::MAX / 4).is_finite());
    // num-bigint's rows: 0.64 per word product and 2.7 per row (`fast::ROW_WORD`,
    // `fast::NUM_BIGINT_ROW`); above the transform's crossover, less than the word products.
    assert!((mul_cost(4, 9) - (0.64 * 36.0 + 2.7 * 4.0)).abs() < 1e-9);
    // num-bigint's rows to 32 words, `fast::karatsuba_mul` from 33, whose rows cost 11.2
    // each besides their word products and whose call costs 97, so 33 words cost more than
    // num-bigint's rows would.
    assert!(mul_cost(33, 33) > mul_cost(32, 32) * (33.0 * 33.0) / (32.0 * 32.0));
    assert!(mul_cost(1 << 16, 1 << 16) < (1u64 << 32) as f64);
}

#[test]
fn sparse_keys_past_u128() {
    // 40 names of degree 9: (10)^40 is past 2^128, so the keys are lists.
    let names: Vec<String> = (0..40).map(|i| format!("v{i}")).collect();
    let refs: Vec<&str> = names.iter().map(String::as_str).collect();
    let sum = refs.join(" + ");
    let id_l = format!("({sum}) ^ 3 * v0 ^ 6");
    let (l, z) = (t(&id_l), t("0"));
    let id = Identity::new(&l, &z, &refs, Carrier::Int);
    assert!(matches!(
        id.keys(&id.shapes(), &id.reachable(&id.sides)),
        Keys::Sparse
    ));
    assert_eq!(
        verdict(
            &id_l,
            &format!("v0 ^ 6 * ({sum}) * ({sum}) ^ 2"),
            &refs,
            Carrier::Int
        ),
        Verdict::Proved
    );
}

#[test]
fn modular_arithmetic() {
    assert_eq!(m61::mul(P - 1, P - 1), 1);
    assert_eq!(m61::pow(0, &BigUint::zero()), 1);
    assert_eq!(m61::pow(3, &BigUint::from(P - 1)), 1);
    assert_eq!(small_mod(-1), P - 1);
    assert_eq!((0..5).map(small).collect::<Vec<_>>(), [0, 1, -1, 2, -2]);
}

/// `x ^ P - x` and `x ^ (2 * P - 1) - x` are zero at every point modulo `P` (Fermat): the two
/// points agree, the normal forms differ, and the search for a witness reads each exponent
/// below `P` and stops at once, where it tried `P - 1` values before.
#[test]
fn a_difference_zero_modulo_p_has_no_witness() {
    assert_eq!(
        verdict("x ^ 2305843009213693951", "x", &["x"], Carrier::Int),
        Verdict::Differs
    );
    assert_eq!(
        verdict(
            "x ^ 4611686018427387901 + y",
            "x + y",
            &["x", "y"],
            Carrier::Int
        ),
        Verdict::Differs
    );
}

/// A sum of the `(index, coefficient)` pairs, like indices merged and zeros dropped.
fn sum_at(pairs: impl IntoIterator<Item = (u128, i64)>) -> Poly<u128> {
    let mut m = std::collections::BTreeMap::new();
    for (k, c) in pairs {
        *m.entry(k).or_insert_with(BigInt::zero) += c;
    }
    Poly {
        den: BigInt::one(),
        terms: m.into_iter().filter(|(_, c)| !c.is_zero()).collect(),
    }
}

/// The support product with no budget, so it never gives way to another method.
fn support(a: &Poly<u128>, b: &Poly<u128>) -> Vec<(u128, BigInt)> {
    let plan = a.plan(b).expect("packed keys");
    a.support_mul(b, &plan, f64::INFINITY, &mut 0.0)
        .expect("no budget")
}

#[test]
fn the_support_product_agrees_with_the_sparse_one() {
    // `((x + y)^k + x)` at radix `2k + 1`, `x` the low digit: indices that no common step
    // reduces, the family the support product is for.
    for k in [1u128, 2, 5, 40] {
        let r = 2 * k + 1;
        let mut binomial = 1i64;
        let a = sum_at(
            (0..=k)
                .map(|i| {
                    let t = (i + (k - i) * r, binomial);
                    binomial = binomial * (k - i) as i64 / (i + 1) as i64;
                    t
                })
                .chain([(1, 1)]),
        );
        assert_eq!(support(&a, &a), a.sparse_mul(&a, true), "k = {k}");
    }
    // (x + y)(x - y) = x^2 - y^2: the middle index cancels, and must not be kept as a zero.
    let (a, b) = (sum_at([(1, 1), (100, 1)]), sum_at([(1, 1), (100, -1)]));
    assert_eq!(
        support(&a, &b),
        vec![(2, BigInt::from(1)), (200, BigInt::from(-1))]
    );
    // One term on a side, and indices past 2^64, whose squares fill all eight digits.
    let wide = sum_at([(3, 2), (1 << 100, -3), ((1 << 120) + 7, 5)]);
    for b in [sum_at([(9, 4)]), wide.clone()] {
        assert_eq!(support(&wide, &b), wide.sparse_mul(&b, wide.squares(&b)));
    }
    // Pseudo-random sums: few distinct sums (on a few progressions) and all distinct ones (the
    // primes must grow), with small coefficients that cancel. A slot test that took a slot of
    // two sums for one, or a coefficient read from a shared slot, would differ here.
    let (mut rng, _) = crate::seed::Rng::fresh("the_support_product_agrees_with_the_sparse_one");
    let mut next = |m: u64| rng.below_u64(m);
    for round in 0..60 {
        let gaps = [3, 1000, 1 << 40][round % 3];
        let (n, m) = (1 + next(80), 1 + next(80));
        let mut side = |n: u64| {
            sum_at((0..n).map(|_| {
                let lane = u128::from(next(4)) * gaps * 97;
                (
                    lane + u128::from(next(50)) * gaps + u128::from(next(2)),
                    next(5) as i64 - 2,
                )
            }))
        };
        let (a, b) = (side(n), side(m));
        if a.terms.is_empty() || b.terms.is_empty() {
            continue;
        }
        assert_eq!(
            support(&a, &b),
            a.sparse_mul(&b, a.squares(&b)),
            "round {round}"
        );
    }
}

#[test]
fn the_square_of_a_wide_index_is_exact() {
    for a in [
        0u128,
        1,
        3,
        u128::from(u64::MAX),
        1 << 64,
        (1 << 64) + 1,
        u128::MAX - 5,
        u128::MAX,
    ] {
        let want = BigUint::from(a) * BigUint::from(a);
        let mut got = square(a).to_vec();
        while got.last() == Some(&0) {
            got.pop();
        }
        assert_eq!(got, want.to_u32_digits(), "a = {a}");
    }
}

#[test]
fn the_product_takes_the_support_product_where_it_is_cheaper() {
    // The shape of `(x + y) ^ k + x` at k = 1024 with coefficients of about 256 bits, like its
    // binomial ones, squared: the sparse product pays (k + 2) (k + 3) / 2 pairs of 4-word
    // coefficients, the dense one a span of about 2k^2 slots, and the support product about 3k
    // sums. Measured by instructions (`crossover poly-support 4 2048 --exact`, 2026-11-27,
    // POLY-support-cost-ranking), the support product does 1.719 times the fallback's work at
    // k = 256, 2.038 at k = 512 and 1.102 at k = 724, and 0.613 at k = 1024; with
    // SUPPORT_COST = 7.5 the product takes it from k = 724 (measured crossover 740). So k = 1024
    // is a shape where it is both cheaper and taken, with a margin of 1.38 in k over the
    // crossover. (k = 640 of the earlier test was below the crossover: the fallback is right
    // there.)
    let k = 1024u128;
    let r = 2 * k + 1;
    let wide = |i: u128| (BigInt::one() << 250u32) + BigInt::from(i);
    let mut terms: std::collections::BTreeMap<u128, BigInt> =
        (0..=k).map(|i| (i + (k - i) * r, wide(i))).collect();
    terms.insert(1, wide(k + 1));
    let a = Poly {
        den: BigInt::one(),
        terms: terms.into_iter().collect(),
    };
    let plan = a.plan(&a).expect("packed keys");
    let budget = plan.support_bound();
    let mut spent = 0.0;
    assert_eq!(
        a.support_mul(&a, &plan, budget, &mut spent),
        Some(a.sparse_mul(&a, true))
    );
    assert!(spent < budget, "{spent} of {budget}");
    // Sides whose pairs are all distinct go to the sparse product: the sampled estimate says so.
    let b = sum_at((0..64u128).map(|i| (i * i * i * 1009 + i, 1)));
    let plan = b.plan(&b).expect("packed keys");
    let budget = plan.support_bound();
    assert_eq!(b.support_mul(&b, &plan, budget, &mut 0.0), None);
}

#[test]
fn the_support_estimate_is_near_the_support_of_the_bench_squares() {
    // The squares of `(x + y)^k + x` at radix `2k + 1` of `crossover poly-support-units`
    // (POLY-support-cost-ranking): `3k + 3` indices, a third of them on the `2 (k + 1)` pairs
    // of `x` with the other side, two pairs each. The draws are seeded by the indices alone
    // (`SupportSetup::seed`), so coefficients of 1 draw what the bench's binomial ones draw.
    // A mean of 32 draws gave 3 to 4 times the units spent at k = 350 and 450 (b22-kernel14,
    // 2026-11-24); the median of group means estimates the bulk, which is at least
    // `2k + 1` indices of `3k + 3`, and the floor `terms - 1` is `2k + 3`. So the estimate
    // must lie within a factor of 1.5 of the support either way.
    for k in [256u128, 304, 332, 350, 354, 362, 412, 450, 512] {
        let r = 2 * k + 1;
        let a = sum_at((0..=k).map(|i| (i + (k - i) * r, 1)).chain([(1, 1)]));
        let s = a.sparse_mul(&a, true).len() as f64;
        assert_eq!(s, (3 * k + 3) as f64, "k = {k}");
        let plan = a.plan(&a).expect("packed keys");
        let setup = a.support_setup(&a, &plan).expect("a setup");
        let estimate = setup.estimate(&mut setup.seed());
        assert!(
            (s / 1.5..=s * 1.5).contains(&estimate),
            "k = {k}: estimated {estimate} for a support of {s}"
        );
    }
}

/// The work the expansion of `term == 0` counts with no limit, and that identity's size.
fn work_of(term: &Term, binders: &[&str]) -> (f64, u64) {
    let zero = lit(0);
    let id = Identity::new(term, &zero, binders, Carrier::Int);
    let shapes = id.shapes();
    let reach = id.reachable(&id.sides);
    let mut budget = Budget::new(f64::INFINITY);
    let done = match id.keys(&shapes, &reach) {
        Keys::Packed(ctx) => id
            .expand::<u128>(&ctx, &reach, &id.sides, &mut budget)
            .is_ok(),
        Keys::Sparse => id
            .expand::<Sparse>(&Packing::none(), &reach, &id.sides, &mut budget)
            .is_ok(),
    };
    assert!(done, "an unbounded budget");
    (budget.spent, id.size)
}

/// The terms read by merging `s` sums of one term each, smallest first ([`Poly::sum`]):
/// `s q + 2 (s - 2^q)` for `q = floor(log2 s)`, each term read once per level of a merge tree
/// whose leaves sit at depths `q` and `q + 1`.
fn merged_terms(s: usize) -> f64 {
    let q = s.ilog2();
    (s * q as usize + 2 * (s - (1 << q))) as f64
}

/// The charges of [`LIMIT`]'s units: a sum of `s` names written `x1 + … + xs` merges its `s`
/// one-word summands two at a time, smallest first, each term read [`SUM_TERM`] and its word
/// [`SUM_WORD`]; a product of two sums in different names, sparse below the dense cost,
/// [`PAIR`] plus one word product, [`CHOICE_UNIT`], for each pair.
#[test]
fn the_charges_are_the_measured_ones() {
    let names: Vec<String> = (0..40).map(|i| format!("x{i}")).collect();
    let binders: Vec<&str> = names.iter().map(String::as_str).collect();
    let sum = |from: usize, n: usize| format!("({})", names[from..from + n].join(" + "));
    for s in 1..=40 {
        let (work, _) = work_of(&t(&sum(0, s)), &binders);
        assert!(
            (work - merged_terms(s) * (SUM_TERM + SUM_WORD)).abs() < 1e-9,
            "{s}: {work}"
        );
    }
    let (work, _) = work_of(&t(&format!("{} * {}", sum(0, 20), sum(20, 20))), &binders);
    let sums = 2.0 * merged_terms(20) * (SUM_TERM + SUM_WORD);
    let pair = PAIR + CHOICE_UNIT * mul_cost(1, 1);
    assert!((work - sums - 400.0 * pair).abs() < 1e-9, "{work}");
}

/// A chain of sums and differences is read as one sum of its summands with their signs, in
/// every shape it is written in, and a partial sum that is read elsewhere is formed once.
#[test]
fn a_chain_of_sums_is_one_sum() {
    let b = ["x", "y", "z", "w"];
    assert_eq!(nf("x - y - z - w", &b), "x - y - z - w");
    assert_eq!(nf("0 - x - y + 2", &b), "-x - y + 2");
    // Left-deep, right-deep and mixed, with subtractions that flip a whole chain.
    assert_eq!(nf("x + y - z + w", &b), nf("w + (x + (y - z))", &b));
    assert_eq!(nf("x - (y - (z - w))", &b), nf("x - y + z - w", &b));
    assert_eq!(nf("x - (y + z + w)", &b), nf("x - y - z - w", &b));
    // Every summand subtracted: the sum is negated once at the end.
    assert_eq!(nf("0 - x - y - z", &b), nf("-(x + y + z)", &b));
    // Summands that cancel, and repeated ones.
    assert_eq!(nf("x + y - x - y + z", &b), nf("z", &b));
    assert_eq!(nf("x + x + x - y", &b), nf("3 * x - y", &b));
    assert_eq!(nf("x - x", &b), nf("0", &b));
    // A summand that is a product or a power is formed first and merged whole.
    assert_eq!(nf("(x + y) * (x - y) + y * y - x * x + z", &b), nf("z", &b));
    // A partial sum shared through a `let` is formed once and read by both chains.
    let shared = let_("s", t("x + y + z"), t("s + w - s + s * s"));
    assert_eq!(
        normal_form(&shared, &b, Carrier::Int).expect("not refused"),
        nf(
            "w + x * x + y * y + z * z + 2 * x * y + 2 * x * z + 2 * y * z",
            &b
        )
    );
    // Rational coefficients with different denominators merge over their common one.
    let r = |s: &str| normal_form(&t(s), &b, Carrier::Rat).expect("expanded");
    assert_eq!(r("x / 2 + x / 3 + y / 6 - x"), r("y / 6 - x / 6"));
}

#[test]
fn a_square_is_chosen_at_its_share() {
    // `t` terms about every `g` indices, squared. `t` is searched from 64 up: the unit tests
    // square from 48 packed words by transforms, the measured leaves only at larger sizes, and
    // only there is a square charged two thirds of a product of two numbers
    // (`num::squares_by_transform`); the search holds with either.
    let square_of = |t: u128, g: u128| {
        let at: Vec<u128> = (0..t).map(|i| g * i + (i * 7) % g).collect();
        packed(&at, 3)
    };
    // Some spacing takes the dense product at its share where the whole cost would have taken
    // the sparse one (POLY-square-choice-cost); which spacing moves with `SQUARE_PAIR_COST`
    // (gap 18 at 20, past it at 50: POLY-square-cost-sizes; 40 since POLY-square-1024-wide),
    // so it is searched for. Both
    // give the same square there. The whole cost is the plan's own for a product that is not
    // a square: one coefficient 2 in place of 3 keeps every size, so the packed integers
    // too, and charges it at the whole `mul_cost`. Were the plan to charge the square
    // its whole cost too, no spacing would differ.
    let shared = |t: u128, g: u128| {
        let a = square_of(t, g);
        let plan = a.plan(&a).expect("packed keys");
        let mut b = a.clone();
        b.terms[0].1 = BigInt::from(2);
        let whole = Choice {
            packed: a.plan(&b).expect("packed keys").choice.packed,
            ..plan.choice
        };
        plan.takes_dense && !whole.takes_dense()
    };
    let (t, g) = (6..14)
        .flat_map(|i| (2..256).map(move |g| (1u128 << i, g)))
        .find(|&(t, g)| shared(t, g))
        .expect("a square taken dense at its share");
    let a = square_of(t, g);
    let plan = a.plan(&a).expect("packed keys");
    let sparse = a.sparse_mul(&a, true);
    assert_eq!(a.dense_mul(&a, plan.slot, plan.step), sparse);
    // About every 256 indices: past the crossover even at the share, the sparse product.
    let a = square_of(64, 256);
    let plan = a.plan(&a).expect("packed keys");
    assert!(!plan.takes_dense, "{:?}", plan.choice);
    assert_eq!(
        a.dense_mul(&a, plan.slot, plan.step),
        a.sparse_mul(&a, true)
    );
}

/// The packed sum of `c * x^k` for each `(k, c)`, denominator 1, sorted and merged.
fn sum_of(terms: &[(u128, BigInt)]) -> Poly<u128> {
    Poly {
        den: BigInt::one(),
        terms: merged(terms.to_vec())
            .into_iter()
            .filter(|(_, c)| !c.is_zero())
            .collect(),
    }
}

#[test]
fn a_square_by_its_pairs_once_agrees_with_the_general_product() {
    let big = BigInt::one() << 200u32;
    let int = BigInt::from;
    let cases: Vec<(&str, Vec<(u128, BigInt)>)> = vec![
        ("empty", vec![]),
        ("one term", vec![(5, int(-7))]),
        ("two terms", vec![(0, int(3)), (9, int(4))]),
        // x^0 x^2 and x^1 x^1 meet at x^2, and the cross products meet at x^2, x^3 and x^4.
        (
            "equal exponents",
            (0..5).map(|k| (k, int(k as i64 + 1))).collect(),
        ),
        // Coefficients of one, two and four words, of both signs.
        (
            "negative and large",
            vec![
                (0, -big.clone()),
                (1, int(i64::MIN)),
                (3, big.clone() * &big + 1),
                (4, int(u64::MAX as i64) - big.clone()),
            ],
        ),
        // (1 + 2x - 2x^2)^2: x^2 is 2^2 + 2 * 1 * -2 = 0, a square and a doubled cross product
        // cancelling.
        (
            "cancel with a square",
            vec![(0, int(1)), (1, int(2)), (2, int(-2))],
        ),
        // (1 + x - x^3 + x^4)^2: x^4 is 2 (1 * 1 + 1 * -1) = 0, cross products cancelling
        // before the doubling.
        (
            "cancel across",
            vec![(0, int(1)), (1, int(1)), (3, int(-1)), (4, int(1))],
        ),
    ];
    for (name, terms) in cases {
        let a = sum_of(&terms);
        assert!(a.squares(&a.clone()), "{name}");
        let square = a.sparse_mul(&a, true);
        assert_eq!(square, a.sparse_mul(&a, false), "{name}");
        assert!(square.iter().all(|(_, c)| !c.is_zero()), "{name}");
        assert!(square.windows(2).all(|w| w[0].0 < w[1].0), "{name}");
        // The same terms in another value are a square too, and `mul` gives the same.
        let b = a.clone();
        let mut budget = Budget::new(f64::INFINITY);
        assert_eq!(
            a.mul(&b, &mut budget).expect("no limit").terms,
            square,
            "{name}"
        );
    }
    // The zero coefficients are gone: x^2 above, x^4 here.
    let a = sum_of(&[(0, int(1)), (1, int(2)), (2, int(-2))]);
    assert!(a.sparse_mul(&a, true).iter().all(|(k, _)| *k != 2));
    // Sparse keys: x, y, x y, x^2 y^3, squared.
    let key = |e: &[(u32, u64)]| Sparse(e.into());
    let mut terms = vec![
        (key(&[(0, 1)]), int(3)),
        (key(&[(1, 1)]), -big.clone()),
        (key(&[(0, 1), (1, 1)]), int(-5)),
        (key(&[(0, 2), (1, 3)]), int(2)),
    ];
    terms.sort_by(|a, b| a.0.cmp(&b.0));
    let a = Poly {
        den: BigInt::one(),
        terms,
    };
    assert_eq!(a.sparse_mul(&a, true), a.sparse_mul(&a, false));
    // Keys that are not packed have no plan: `mul` takes the sparse square, charged its
    // 4 * 5 / 2 pairs at a square's cost, each with a product of 4 by 4 words (2^200),
    // 16 in the units of `mul_cost`.
    let charge = 10.0 * (PAIR + CHOICE_UNIT * (SQUARE_PAIR_COST + mul_cost(4, 4)));
    assert!((a.sparse_charge(&a, true) - charge).abs() < 1e-9);
    let mut budget = Budget::new(1e6);
    let square = a.mul(&a.clone(), &mut budget).expect("within the budget");
    assert_eq!(square.terms, a.sparse_mul(&a, false));
    assert!((1e6 - budget.left() - charge).abs() < 1e-6);
}

#[test]
fn a_square_counts_each_unordered_pair_once() {
    // 64 terms about every 4096 indices: far past the crossover, the sparse product.
    let at: Vec<u128> = (0..64).map(|i| 4096 * i + (i * 7) % 13).collect();
    let a = packed(&at, 3);
    let plan = a.plan(&a).expect("packed keys");
    assert!(plan.square && !plan.takes_dense);
    // 64 * 65 / 2 pairs, not 64 * 64.
    assert_eq!(plan.choice.pairs, 2080.0);
    let pair = PAIR + CHOICE_UNIT * (SQUARE_PAIR_COST + mul_cost(1, 1));
    assert!((plan.sparse - 2080.0 * pair).abs() < 1e-6);
    assert!((a.sparse_charge(&a, true) - plan.sparse).abs() < 1e-6);
    // Not a square: the same monomials with other coefficients, every ordered pair.
    let b = packed(&at, -3);
    let plan = a.plan(&b).expect("packed keys");
    assert!(!plan.square);
    assert_eq!(plan.choice.pairs, 4096.0);
    let ordered = PAIR + CHOICE_UNIT * mul_cost(1, 1);
    assert!((plan.sparse - 4096.0 * ordered).abs() < 1e-6);
    // Through the whole normal form: a sum of 20 names squared is charged its 210 pairs, each
    // at a square's cost.
    let names: Vec<String> = (0..20).map(|i| format!("x{i}")).collect();
    let binders: Vec<&str> = names.iter().map(String::as_str).collect();
    let sum = format!("({})", names.join(" + "));
    let (square, _) = work_of(&t(&format!("{sum} * {sum}")), &binders);
    let (sum, _) = work_of(&t(&sum), &binders);
    assert!(
        (square - 2.0 * sum - 210.0 * pair).abs() < 1e-9,
        "{square} {sum}"
    );
}

/// `2 ^ 64 + 1`, the least exponent past `u64::MAX`.
const WIDE: &str = "18446744073709551617";

/// The budgets made and the work spent from them while `f` runs, on this thread.
fn tally<R>(f: impl FnOnce() -> R) -> (R, usize, f64) {
    TALLY.with(|t| t.set((0, 0.0)));
    let r = f();
    let (budgets, spent) = TALLY.with(std::cell::Cell::get);
    (r, budgets, spent)
}

#[test]
fn one_decide_spends_at_most_four_budgets() {
    // The path that makes all four budgets of `LIMIT`'s doc: a wide power under a factor, so
    // `Identity::factored`'s `too_wide` folds its base (1), the factors are expanded and
    // differ (2), `Identity::decide`'s own `too_wide` folds it again (3), and the sides are
    // expanded (4). The identity is true: `(1 + x) * (1 + y)` on both sides.
    let l = format!("((2 - 1) ^ {WIDE} + x) * (1 + y)");
    let r = "(x * (1 + y) + (1 + y)) * 1";
    let (v, budgets, spent) = tally(|| verdict(&l, r, &["x", "y"], Carrier::Int));
    assert_eq!(v, Verdict::Proved);
    assert_eq!(budgets, 4);
    assert!(spent <= 4.0 * LIMIT, "{spent}");
    // A refused identity on the same path spends more than one limit in all: the factors
    // `p + 1` and `p * q + q` are expanded within the limit, and then the sides, whose two
    // products `p * q` pass it. The old doc's "a refusal costs at most the limit" fails here.
    // One `p * q` is charged about 11.8 M units at n = 700: 701^2 sparse pairs of 11-word
    // coefficients (n = 460 was proved once a pair's word products were charged at
    // `CHOICE_UNIT`, POLY-support-bench).
    let n = 700;
    let p = format!("(1 + x) ^ {n}");
    let q = format!("(1 + y) ^ {n}");
    let l = format!("({p} + (2 - 1) ^ {WIDE}) * {q}");
    let r = format!("({p} * {q} + {q}) * 1");
    let (d, budgets, spent) = tally(|| decide(&t(&l), &t(&r), &["x", "y"], Carrier::Int));
    assert!(matches!(d.verdict, Verdict::Refused(_)), "{:?}", d.verdict);
    assert_eq!(budgets, 4);
    assert!(spent > LIMIT && spent <= 4.0 * LIMIT, "{spent}");
    // `normal_form` makes two: `too_wide`'s fold and the expansion.
    let (f, budgets, _) =
        tally(|| normal_form(&t(&format!("(2 - 1) ^ {WIDE} + x")), &["x"], Carrier::Int));
    assert_eq!(f.as_deref(), Ok("x + 1"));
    assert_eq!(budgets, 2);
}

#[test]
fn the_content_is_the_gcd_of_the_magnitudes_and_stops_at_1() {
    let c = |xs: &[BigInt]| content(xs.iter());
    let b = |s: &str| s.parse::<BigInt>().expect("an integer");
    assert_eq!(c(&[]), BigInt::from(0));
    assert_eq!(c(&[b("-4")]), BigInt::from(4));
    assert_eq!(c(&[b("6"), b("-10")]), BigInt::from(2));
    // Wide coefficients with a wide common factor `2^70 * 3^50`.
    let f = BigInt::from(2).pow(70u32) * BigInt::from(3).pow(50u32);
    assert_eq!(c(&[&f * 5, -&f * 7, &f * 35]), f.clone());
    // Negative control: one coefficient prime to the rest gives 1, whatever follows it.
    assert_eq!(c(&[&f * 5, b("7"), &f * 7]), BigInt::from(1));
    assert_ne!(c(&[&f * 5, &f * 7]), BigInt::from(1));
}

#[test]
fn a_wide_power_of_a_wide_power_of_2_is_refused_at_the_inner_power() {
    // `folded_bases` expands the outer power's base `2 ^ E`, so `Poly::pow`'s wide branch
    // runs with base 2 and answers 1, a wrong value; `too_wide` refuses at the inner power,
    // built first, before that value is read (the induction at `Identity::folded_bases`).
    let inner = format!("2 ^ {WIDE}");
    let e =
        normal_form(&t(&format!("({inner}) ^ {WIDE}")), &[], Carrier::Int).expect_err("refused");
    assert_eq!(e.why, Refused::Exponent);
    assert_eq!(e.product, t(&inner).to_string());
}

#[test]
fn a_wide_power_of_a_base_of_degree_0_with_a_name_is_folded() {
    // `x ^ 0` is of degree 0 and reaches the name `x`: the base is expanded with the identity's
    // keys, not with no packing (which held no stride for `x`, an index past the end).
    let one = normal_form(&t(&format!("(x ^ 0) ^ {WIDE} + x")), &["x"], Carrier::Int);
    assert_eq!(one.as_deref(), Ok("x + 1"));
    let two = format!("(x ^ 0 + 1) ^ {WIDE}");
    let e = normal_form(&t(&two), &["x"], Carrier::Int).expect_err("refused");
    assert_eq!(e.why, Refused::Exponent);
    assert_eq!(e.product, t(&two).to_string());
    let l = format!("(x ^ 0) ^ {WIDE} * y");
    assert_eq!(
        verdict(&l, "y * 1", &["x", "y"], Carrier::Int),
        Verdict::Proved
    );
}
