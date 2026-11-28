//! `rat` of a value that is an `int` or a `rat` (item TEST-rat-cast-of-int-or-rat, from
//! STUDY-int-subset-rat). A cast keeps an atom only where its operand can give it (DESIGN.md,
//! "Casts are domain proofs"; QUESTIONS A36): `rat` of an `int` is exact and `rat` of a `rat` is
//! the value itself, so `rat(x)` with `x: int | rat` is a plain `rat`, with no `#invalid`, no
//! `#NaN` and no `#overflow`. The negative controls: with `x: int | String` the `String` arrow
//! keeps `#invalid`, with `x: int | f64` the `f64` arrow keeps `#NaN` and `#overflow`, and with
//! `x: int | bool` no arrow of `rat` takes the `bool`, so the cast is rejected.

use zed_tests::step_helpers::l01_16_elaboration::value;
use zed_tests::step_helpers::l01_26_type_resolution::{sig, type_errors};

/// The signature of `f` in `src`, which checks with no error.
fn sig_f(src: &str) -> String {
    assert_eq!(type_errors(src), Vec::<String>::new(), "{src}");
    sig(src, "f")
}

#[test]
fn rat_of_an_int_or_a_rat_has_no_atom() {
    let src = "f(x: int | rat) = rat(x);\n";
    assert_eq!(sig_f(src), "(x: int | rat) -> rat", "{src}");
    // The same with the members in the other order. (A `type` alias of the union is not
    // tested: this zedc rejects every type declaration as not yet supported.)
    let src = "f(x: rat | int) = rat(x);\n";
    let t = sig_f(src);
    assert!(!t.contains('#'), "{src}: {t}");
    // Each member gives its value: the `int` exactly, the `rat` unchanged.
    for (arg, v) in [
        ("3", "3r"),
        ("-(2^70)", "-1180591620717411303424r"),
        ("5r/2r", "5r/2r"),
    ] {
        let src = format!("f(x: int | rat) = rat(x);\ny = f(x: {arg});\n");
        assert_eq!(type_errors(&src), Vec::<String>::new(), "{src}");
        assert_eq!(value(&src, "y"), v, "{src}");
    }
}

#[test]
fn rat_of_an_int_or_a_string_or_float_keeps_the_atoms_of_that_member() {
    for (src, ty) in [
        (
            "f(x: int | String) = rat(x);\n",
            "(x: int | String) -> rat | #invalid",
        ),
        (
            "f(x: int | f64) = rat(x);\n",
            "(x: int | f64) -> rat | #NaN | #overflow",
        ),
    ] {
        assert_eq!(sig_f(src), ty, "{src}");
    }
}

#[test]
fn rat_of_an_int_or_a_bool_is_rejected() {
    // No arrow of `rat` takes a `bool`, so the cast is refused rather than typed.
    let src = "f(x: int | bool) = rat(x);\n";
    let errors = type_errors(src);
    assert_eq!(errors.len(), 1, "{src}: {errors:?}");
}
