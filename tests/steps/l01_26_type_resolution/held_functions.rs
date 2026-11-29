//! A tuple may hold a function at any depth, and building one is no error (DESIGN.md step
//! L1.17, QUESTIONS A43). A use that needs data, `==` here, is reported once, at that use, with
//! its derivation: not again at each tuple, binding or call the function flows through, each
//! of which meets the same value, so that fixing the one error fixes them all
//! (CHK-held-cascade). A function at the bottom of `n` nested tuples once gave `n` errors, each
//! with a derivation `O(n)` notes long, and the checker walked each binding's type again to
//! solve and name its variables: `O(n^2)` in all.

use zedc::check::ty::Ty;

use super::{info, type_errors};

/// `int(2)`, not `2`: a bare `2` takes the carrier of `x` (steps L1.26a, L1.26b), so `scale`
/// would be generic, and a generic function held by `n` bindings checks in time quadratic in
/// `n`, on main too (follow-up GENERIC-nested-quadratic).
const SCALE: &str = "scale(positional x) = x * int(2);\n";

/// The one error `{name} == #b` gives, where `name` is a value of `value`, which holds `scale`.
fn compares_scale(name: &str, value: &str) -> String {
    format!(
        "Cannot compare a value that may hold a function: `{name} : {value}` in `{name} == #b`. \
         [{name} == #b]"
    )
}

/// `text` with `same = t == #b;` added: an operand that is data, so the one error is the
/// other operand's.
fn compared(text: &str, t: &str) -> String {
    format!("{text}same = {t} == #b;\n")
}

#[test]
fn a_function_in_nested_tuples_is_one_error_where_it_is_compared() {
    let text = format!("{SCALE}settings = ((scale, 1), 2);\n");
    assert_eq!(type_errors(&text), Vec::<String>::new());
    assert_eq!(
        type_errors(&compared(&text, "settings")),
        [compares_scale("settings", "((int -> int, 1), 2)")]
    );
}

#[test]
fn a_function_in_a_tuple_named_and_nested_again_is_one_error_where_it_is_compared() {
    let text = format!("{SCALE}pair = (scale, 1);\ntriple = (pair, 2);\nfour = (triple, 3);\n");
    assert_eq!(type_errors(&text), Vec::<String>::new());
    assert_eq!(
        type_errors(&compared(&text, "four")),
        [compares_scale("four", "(((int -> int, 1), 2), 3)")]
    );
}

#[test]
fn a_function_wrapped_in_tuples_by_calls_is_one_error_where_it_is_compared() {
    // The tuple is made in `wrap`, from a variable, and the calls put the function in it; only
    // the `==` on the result needs data.
    let wrap = "wrap(positional x) = (x, 1);\n";
    let once = format!("{SCALE}{wrap}boxed = wrap(scale);\n");
    let twice = format!("{SCALE}{wrap}boxed = wrap(wrap(scale));\n");
    for (text, value) in [(&once, "(int -> int, 1)"), (&twice, "((int -> int, 1), 1)")] {
        assert_eq!(type_errors(text), Vec::<String>::new(), "{text}");
        assert_eq!(
            type_errors(&compared(text, "boxed")),
            [compares_scale("boxed", value)],
            "{text}"
        );
    }
    let data = format!("{wrap}boxed = wrap(wrap(2));\nsame = boxed == boxed;\n");
    assert_eq!(type_errors(&data), Vec::<String>::new());
}

#[test]
fn a_union_in_a_function_written_twice_in_a_type_is_named() {
    // The function's type is one part of the type graph, held at two places and placed once
    // (FAIL-nested-display-headline-type-growth); the type writes it in full at both, so the
    // union in it is written twice and is named, as when the function was written as a tree.
    let text = "h(positional k: int | String) = 1;\nt1 = (h, 1);\nt2 = (t1, h);\n";
    assert_eq!(type_errors(text), Vec::<String>::new());
    assert_eq!(
        type_errors(&compared(text, "t2")),
        [
            "Cannot compare a value that may hold a function: `t2 : ((Part1 -> 1, 1), Part1 -> 1)` \
          in `t2 == #b`.\n  Part1 stands for a part written more than once:\n    type Part1 = \
          int | String; [t2 == #b]"
        ]
    );
}

#[test]
fn two_functions_in_tuples_are_one_error_where_they_are_compared() {
    // The tuples are no error; the `==` on the tuple of both is one. A bare `1` takes the
    // carrier of `x`, so `shift` is generic.
    let text = format!(
        "{SCALE}shift(positional x) = x + 1;\na = (scale, 1);\nb = (shift, 1);\nc = (a, b);\n"
    );
    assert_eq!(type_errors(&text), Vec::<String>::new());
    assert_eq!(type_errors(&compared(&text, "c")).len(), 1);
}

/// `scale` at the bottom of `n` tuples written in one expression, compared with `==`.
pub(super) fn in_one_expression(n: usize) -> String {
    let text = format!("{SCALE}t = {}scale{};\n", "(".repeat(n), ", 1)".repeat(n));
    compared(&text, "t")
}

/// `scale` in a tuple, then `n - 1` bindings each putting the last in a tuple, compared with
/// `==`.
pub(super) fn in_named_steps(n: usize) -> String {
    let mut text = format!("{SCALE}t0 = (scale, 1);\n");
    text.extend((1..n).map(|i| format!("t{i} = (t{}, 1);\n", i - 1)));
    compared(&text, &format!("t{}", n - 1))
}

/// `scale` wrapped in a tuple by `n` nested calls of `wrap`, compared with `==`.
pub(super) fn in_calls(n: usize) -> String {
    let wrap = "wrap(positional x) = (x, 1);\n";
    let text = format!(
        "{SCALE}{wrap}t = {}scale{};\n",
        "wrap(".repeat(n),
        ")".repeat(n)
    );
    compared(&text, "t")
}

/// `((… (T, T) …, T), T)`, `n` tuples deep, printed `((… (_, _) …, _), _)` as `T` is named by
/// no function around.
pub(super) fn nested(n: usize) -> Ty {
    let t = Ty::var("T".into());
    (0..n).fold(t.clone(), |inner, _| Ty::tuple(vec![inner, t.clone()]))
}

#[test]
fn a_type_a_few_tuples_deep_prints_its_variables_as_underscores() {
    // A small instance of the benchmarks
    // `bench::held_functions::a_type_8000_tuples_deep_prints_and_drops_on_a_2_mib_stack` and
    // `bench::held_functions::a_type_31250_tuples_deep_prints_and_drops_on_a_256_kib_stack`.
    assert_eq!(nested(0).to_string(), "_");
    assert_eq!(nested(2).to_string(), "((_, _), _)");
    let n = 5;
    assert_eq!(
        nested(n).to_string(),
        format!("{}_{}", "(".repeat(n), ", _)".repeat(n))
    );
}

/// `leaf` in an atom at the bottom of `n` levels of an atom around a tuple, compared with `==`.
pub(super) fn in_atoms_and_tuples(n: usize, leaf: &str) -> String {
    format!(
        "{SCALE}t = {}#a({leaf}){};\nsame = t == #b;\n",
        "#a((".repeat(n),
        ", 1))".repeat(n)
    )
}

/// `leaf` after `n` integers in the payload of one atom, compared with `==`.
pub(super) fn in_a_wide_payload(n: usize, leaf: &str) -> String {
    let items: String = (0..n).map(|i| format!("{i}, ")).collect();
    format!("{SCALE}t = #a({items}{leaf});\nsame = t == #b;\n")
}

#[test]
fn a_function_in_an_atom_s_payload_is_one_error() {
    // A payload and a tuple may hold a function (DESIGN.md, `#atom(t)`, step L1.17), and `==`
    // compares payloads: the function is reported once, at the `==`.
    assert_eq!(
        type_errors(&in_atoms_and_tuples(3, "scale")),
        [compares_scale(
            "t",
            "#a((#a((#a((#a(int -> int), 1)), 1)), 1))"
        )]
    );
    assert_eq!(
        type_errors(&in_a_wide_payload(3, "scale")),
        [compares_scale("t", "#a(0, 1, 2, int -> int)")]
    );
    assert_eq!(
        type_errors(&in_atoms_and_tuples(3, "1")),
        Vec::<String>::new()
    );
    assert_eq!(
        type_errors(&in_a_wide_payload(3, "1")),
        Vec::<String>::new()
    );
}

/// `leaf` at the bottom of `n` atoms nested directly in atoms in one expression, compared
/// with `==`.
pub(super) fn in_atoms(n: usize, leaf: &str) -> String {
    format!(
        "{SCALE}t = {}{leaf}{};\nsame = t == #b;\n",
        "#a(".repeat(n),
        ")".repeat(n)
    )
}

/// `leaf` in an atom, then `n - 1` bindings each putting the last in an atom, compared with
/// `==`.
pub(super) fn in_atoms_by_bindings(n: usize, leaf: &str) -> String {
    let mut text = format!("{SCALE}t0 = #a({leaf});\n");
    text.extend((1..n).map(|i| format!("t{i} = #a(t{});\n", i - 1)));
    text.push_str(&format!("same = t{} == #b;\n", n - 1));
    text
}

/// `leaf` put in an atom by `n` nested calls of `wrap`, compared with `==`.
pub(super) fn in_atoms_by_calls(n: usize, leaf: &str) -> String {
    format!(
        "{SCALE}wrap(positional x) = #a(x);\nt = {}{leaf}{};\nsame = t == #b;\n",
        "wrap(".repeat(n),
        ")".repeat(n)
    )
}

#[test]
fn a_function_in_atoms_nested_in_atoms_is_refused_by_equality() {
    // A payload may hold a function (DESIGN.md, `#atom(t)`), and `==` compares payloads.
    type Family = fn(usize, &str) -> String;
    for (text, name) in [
        (in_atoms as Family, "t"),
        (in_atoms_by_bindings, "t2"),
        (in_atoms_by_calls, "t"),
    ] {
        assert_eq!(
            type_errors(&text(3, "scale")),
            [compares_scale(name, "#a(#a(#a(int -> int)))")]
        );
        assert_eq!(type_errors(&text(3, "1")), Vec::<String>::new());
    }
}

/// `leaf` in an atom, then `n - 1` bindings each putting the last twice in an atom, so the
/// payloads are shared and their tree has `2^n` leaves, compared with `==`.
pub(super) fn in_atoms_twice(n: usize, leaf: &str) -> String {
    let mut text = format!("{SCALE}t0 = #a({leaf}, 1);\n");
    text.extend((1..n).map(|i| format!("t{i} = #a(t{0}, t{0});\n", i - 1)));
    text.push_str(&format!("same = t{} == #b;\n", n - 1));
    text
}

/// [`in_atoms_twice`] inside a generic function, on its parameter, then called with `leaf`:
/// the call replaces the parameter's variable in a type of `n` shapes with `2^n` paths
/// through them.
pub(super) fn in_atoms_twice_in_a_function(n: usize, leaf: &str) -> String {
    let mut text = format!("{SCALE}g(positional x) {{\n  t0 = #a(x, x);\n");
    text.extend((1..n).map(|i| format!("  t{i} = #a(t{0}, t{0});\n", i - 1)));
    text.push_str(&format!(
        "  return t{};\n}}\nt = g({leaf});\nsame = t == #b;\n",
        n - 1
    ));
    text
}

/// The notes of the one error of `text`, each as the text it is at, then the note.
fn notes_of(text: &str) -> Vec<String> {
    let (i, _) = info(text);
    assert_eq!(i.errors.len(), 1, "{text}: {:?}", i.errors);
    i.errors[0]
        .notes
        .iter()
        .map(|n| format!("[{}] {}", &text[n.span.start..n.span.end], n.text))
        .collect()
}

/// The note at `at` that opens each derivation below: the value of `value` holds `scale`.
fn holds_scale(at: &str, value: &str) -> String {
    format!("[{at}] `{value}` holds the function `int -> int`")
}

/// The notes on `scale` and what data is, at `at`, which end each derivation below.
fn scale_and_data(at: &str) -> [String; 3] {
    [
        "[scale] `scale` is int -> int here".into(),
        "[scale(positional x) = x * int(2);] `scale` is declared here with no type written for `x` or its result; the type the checker found for `scale` is `int -> int`".into(),
        format!("[{at}] data is a value that holds no function at any depth"),
    ]
}

/// The number of notes the one error of [`in_one_expression`] has: [`holds_scale`], one for
/// the name, one for its definition, one for the tuples, which names the function's place by a
/// path (`.0.0.0`; row MSG-shared-print), and [`scale_and_data`].
pub(super) fn notes_in_one_expression(_: usize) -> usize {
    7
}

/// The number of notes the one error of [`in_named_steps`] has: [`holds_scale`], three for
/// each binding, the name, its definition and its tuple, and [`scale_and_data`].
pub(super) fn notes_in_named_steps(n: usize) -> usize {
    3 * n + 4
}

/// The number of notes the one error of [`in_calls`] has: [`holds_scale`], the name, its
/// definition, the outer call with its type and the declaration of `wrap`, and what data is.
pub(super) fn notes_in_calls(_: usize) -> usize {
    6
}

#[test]
fn a_function_in_nested_tuples_is_one_error_with_the_path_to_it() {
    // A small instance of the benchmark
    // `bench::held_functions::a_function_in_many_nested_tuples_is_one_error_in_linear_time`.
    // Each name the function passes through to the `==` is a step with no type printed, so the
    // notes grow with the program and not with the types of its steps; tuples written one inside
    // another are one step, naming the function's place by a path (row MSG-shared-print).
    let mut expected: Vec<String> = [
        "[t] `t` holds the function here",
        "[(((scale, 1), 1), 1)] `t` is defined here",
        "[(((scale, 1), 1), 1)] this tuple holds the function at `.0.0.0`",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t == #b", "(((int -> int, 1), 1), 1)"));
    expected.extend(scale_and_data("t == #b"));
    assert_eq!(notes_of(&in_one_expression(3)), expected);
    let mut expected: Vec<String> = [
        "[t2] `t2` holds the function here",
        "[(t1, 1)] `t2` is defined here",
        "[(t1, 1)] this tuple holds the function",
        "[t1] `t1` holds the function here",
        "[(t0, 1)] `t1` is defined here",
        "[(t0, 1)] this tuple holds the function",
        "[t0] `t0` holds the function here",
        "[(scale, 1)] `t0` is defined here",
        "[(scale, 1)] this tuple holds the function",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t2 == #b", "(((int -> int, 1), 1), 1)"));
    expected.extend(scale_and_data("t2 == #b"));
    assert_eq!(notes_of(&in_named_steps(3)), expected);
    for (text, count) in [
        (in_one_expression(3), notes_in_one_expression(3)),
        (in_named_steps(3), notes_in_named_steps(3)),
        (in_calls(3), notes_in_calls(3)),
    ] {
        assert_eq!(notes_of(&text).len(), count, "{text}");
    }
}

#[test]
fn a_function_in_an_atom_s_payload_is_shown_through_each_atom() {
    let mut expected: Vec<String> = [
        "[t1] `t1` holds the function here",
        "[#a(t0)] `t1` is defined here",
        "[#a(t0)] this atom `#a` holds the function in its payload",
        "[t0] `t0` holds the function here",
        "[#a(scale)] `t0` is defined here",
        "[#a(scale)] this atom `#a` holds the function in its payload",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t1 == #b", "#a(#a(int -> int))"));
    expected.extend(scale_and_data("t1 == #b"));
    assert_eq!(notes_of(&in_atoms_by_bindings(2, "scale")), expected);
}

#[test]
fn a_part_with_no_function_is_left_out_of_the_path() {
    // `(1, 2)` holds no function, so no step shows it; its literals get no note either.
    let text = format!("{SCALE}t = ((1, 2), (scale, 3));\nsame = t == #b;\n");
    let mut expected: Vec<String> = [
        "[t] `t` holds the function here",
        "[((1, 2), (scale, 3))] `t` is defined here",
        "[((1, 2), (scale, 3))] this tuple holds the function at `.1.0`",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t == #b", "((1, 2), (int -> int, 3))"));
    expected.extend(scale_and_data("t == #b"));
    assert_eq!(notes_of(&text), expected);
}

/// `leaf` an entry of a family, then `n - 1` bindings each putting the last in a family,
/// compared with `==`.
pub(super) fn in_families_by_bindings(n: usize, leaf: &str) -> String {
    let mut text = format!("{SCALE}t0 = {{ \"k\" -> {leaf} }};\n");
    text.extend((1..n).map(|i| format!("t{i} = {{ \"k\" -> t{} }};\n", i - 1)));
    compared(&text, &format!("t{}", n - 1))
}

/// `leaf` at the bottom of `n` families nested in one expression, compared with `==`.
pub(super) fn in_families_in_one_expression(n: usize, leaf: &str) -> String {
    let text = format!(
        "{SCALE}t = {}{leaf}{};\n",
        "{ \"k\" -> ".repeat(n),
        " }".repeat(n)
    );
    compared(&text, "t")
}

/// A family whose entries hold a function is not data (DESIGN.md L1.17: "a value that holds a
/// function is a type error there"; row FAIL-check-family-of-functions-as-data): `==` on it is
/// one error, and its derivation shows each family and name the function passes through, as
/// it does for tuples. Small instance of
/// `bench::held_functions::nested_families_are_checked_as_data_in_linear_time`.
#[test]
fn a_function_in_nested_families_is_one_error_with_the_path_to_it() {
    let mut expected: Vec<String> = [
        "[t1] `t1` holds the function here",
        "[{ \"k\" -> t0 }] `t1` is defined here",
        "[{ \"k\" -> t0 }] this family holds the function in an entry",
        "[t0] `t0` holds the function here",
        "[{ \"k\" -> scale }] `t0` is defined here",
        "[{ \"k\" -> scale }] this family holds the function in an entry",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t1 == #b", "\"k\" -> \"k\" -> int -> int"));
    expected.extend(scale_and_data("t1 == #b"));
    assert_eq!(notes_of(&in_families_by_bindings(2, "scale")), expected);
    let mut expected: Vec<String> = [
        "[t] `t` holds the function here",
        "[{ \"k\" -> { \"k\" -> scale } }] `t` is defined here",
        "[{ \"k\" -> { \"k\" -> scale } }] this family holds the function in an entry",
        "[{ \"k\" -> scale }] this family holds the function in an entry",
    ]
    .map(String::from)
    .into();
    expected.insert(0, holds_scale("t == #b", "\"k\" -> \"k\" -> int -> int"));
    expected.extend(scale_and_data("t == #b"));
    assert_eq!(
        notes_of(&in_families_in_one_expression(2, "scale")),
        expected
    );
    // An array, a family in a tuple and a tuple in a family, each a step of the path.
    for (text, step) in [
        (
            format!("{SCALE}t = [scale, scale];\nsame = t == #b;\n"),
            "[[scale, scale]] this array holds the function in an element",
        ),
        (
            format!("{SCALE}t = ({{ \"k\" -> scale }}, 1);\nsame = t == #b;\n"),
            "[{ \"k\" -> scale }] this family holds the function in an entry",
        ),
        (
            format!("{SCALE}t = {{ \"k\" -> (scale, 1) }};\nsame = t == #b;\n"),
            "[(scale, 1)] this tuple holds the function",
        ),
    ] {
        let notes = notes_of(&text);
        assert!(notes.iter().any(|n| n == step), "{text}\n{notes:#?}");
    }
    // The same families of data are data, and `==` takes them.
    for text in [
        in_families_by_bindings(3, "1"),
        in_families_in_one_expression(3, "1"),
    ] {
        assert_eq!(type_errors(&text), Vec::<String>::new(), "{text}");
    }
}

/// One family held in two entries of another is read once: the memo of what its entries hold
/// is filled at the first and found at the second ([`Sig::holds_fn_as_data`]; row
/// TEST-types-unreached-paths-3). Holding a function, the outer family is not data and `==`
/// on it is one error (DESIGN.md L1.17); holding an int, it is data.
#[test]
fn a_family_held_in_two_entries_of_another_is_data_exactly_when_its_entries_are() {
    let held = |leaf: &str| {
        compared(
            &format!("{SCALE}t0 = {{ \"k\" -> {leaf} }};\nt1 = {{ \"a\" -> t0, \"b\" -> t0 }};\n"),
            "t1",
        )
    };
    let errors = type_errors(&held("scale"));
    assert_eq!(errors.len(), 1, "{errors:#?}");
    assert!(
        errors[0].starts_with("Cannot compare a value that may hold a function: `t1 : "),
        "{errors:#?}"
    );
    assert_eq!(type_errors(&held("1")), Vec::<String>::new());
}

/// Each use DESIGN.md L1.17 reserves for data rejects a family whose entries are functions:
/// showing it, by interpolation or `String`, and `==` and `!=`. The family is the one of
/// `function_in_family.rs`, whose entries are generic lambdas.
#[test]
fn each_use_that_needs_data_rejects_a_family_of_functions() {
    let b = "b = { \"a\" -> (y -> y + 1), \"b\" -> (y -> y * 2) };\n";
    // The two lambdas' variables are two, so they print by two names (DESIGN.md
    // sec:diagnostics, "Types in a message": each the next name the message does not write).
    let fam = "(\"a\" | \"b\") -> (T -> T for T in int | f32 | f64 | rat) \
               | (U -> U for U in int | f32 | f64 | rat)";
    let show = "Cannot show a value that may hold a function: ";
    let compare = "Cannot compare a value that may hold a function: ";
    for (use_, want) in [
        (
            "a = \"${b}\";\n",
            format!("{show}`b : {fam}` in `\"${{b}}\"`."),
        ),
        (
            "a = String(b);\n",
            format!("{show}`b : {fam}` in `String(b)`."),
        ),
        // An operand that is data, so the one error is the family's.
        (
            "a = b == #c;\n",
            format!("{compare}`b : {fam}` in `b == #c`."),
        ),
        (
            "a = b != #c;\n",
            format!("{compare}`b : {fam}` in `b != #c`."),
        ),
        // Through a tuple, an atom, an outer family and a generic parameter.
        (
            "t = (b, 1);\na = \"${t}\";\n",
            format!("{show}`t : ({fam}, 1)` in `\"${{t}}\"`."),
        ),
        (
            "t = #box(b);\na = t == #c;\n",
            format!("{compare}`t : #box({fam})` in `t == #c`."),
        ),
        (
            "t = { 1 -> b };\na = \"${t}\";\n",
            format!("{show}`t : 1 -> {fam}` in `\"${{t}}\"`."),
        ),
        (
            "show(positional v) = \"${v}\";\na = show(b);\n",
            format!("{show}`{fam}` in `show(b)`."),
        ),
    ] {
        let text = format!("{b}{use_}");
        let got = type_errors(&text);
        assert_eq!(got.len(), 1, "{text}\n{got:#?}");
        assert!(got[0].starts_with(&want), "{text}\n{got:#?}");
    }
    // Two operands holding a function are an error each, for a family as for a tuple, where
    // the two refusals differ. One operand written twice, `t == t`, is one refusal: the second
    // would repeat the first, the same text at the same span (TEST-harness-duplicate-eq-error).
    let t = "f(positional y) = y + int(1);\nt = (f, 1);\nu = (f, 2);\na = t == u;\n";
    assert_eq!(type_errors(t).len(), 2, "{t}");
    let t = "f(positional y) = y + int(1);\nt = (f, 1);\na = t == t;\n";
    assert_eq!(type_errors(t).len(), 1, "{t}");
    assert_eq!(type_errors(&format!("{b}a = b == b;\n")).len(), 1);
    // A family made by `map` from a family of data holds the functions `map` puts in it.
    let text = "b = { \"a\" -> 1 }.map(r -> (y -> y + r));\na = \"${b}\";\n";
    let got = type_errors(text);
    assert_eq!(got.len(), 1, "{text}\n{got:#?}");
    assert!(
        got[0].starts_with(
            "Cannot show a value that may hold a function: `b : \"a\" -> int -> int` in \
             `\"${b}\"`."
        ),
        "{text}\n{got:#?}"
    );
}

/// "Keys require a decidable equality" (DESIGN.md, the corner rules of sec:type_resolution),
/// and `==` on a function is a type error until EQ-tabulate (L1.17), so a key that holds a
/// function is rejected: a key of a map display, an element of a set, and the key an `in`
/// tests. These once ran and stopped as "a bug in zedc itself". Small instance of
/// `bench::held_functions::keys_of_a_display_and_in_tests_are_checked_as_data_in_linear_time`.
#[test]
fn a_key_that_holds_a_function_is_rejected() {
    let b = "b = { \"a\" -> (y -> y + 1) };\n";
    let key = "Cannot use a value that may hold a function as a key: ";
    for (use_, piece, whole, at) in [
        (
            "c = { scale -> 1 };\n",
            "scale : int -> int",
            "scale -> 1",
            "scale",
        ),
        (
            "c = { (scale, 1) -> 1 };\n",
            "(scale, 1) : (int -> int, 1)",
            "(scale, 1) -> 1",
            "(scale, 1)",
        ),
        ("c = { scale };\n", "scale : int -> int", "", "scale"),
        (
            "c = { b -> 1 };\n",
            "b : \"a\" -> (T -> T for T in int | f32 | f64 | rat)",
            "b -> 1",
            "b",
        ),
        (
            "c = (scale, 1) in { 1 -> 1 };\n",
            "(scale, 1) : (int -> int, 1)",
            "(scale, 1) in { 1 -> 1 }",
            "(scale, 1)",
        ),
    ] {
        let text = format!("{SCALE}{b}{use_}");
        let got = type_errors(&text);
        // A set's element names no expression it lies in: its entry is itself.
        let within = match whole {
            "" => String::new(),
            w => format!(" in `{w}`"),
        };
        assert_eq!(got, [format!("{key}`{piece}`{within}. [{at}]")], "{text}");
    }
    // Keys that are data, a tuple and a family of data among them, are accepted.
    let text = "d = { \"a\" -> 1 };\nc = { (1, 2) -> 1 };\ng = { d -> 2 };\ne = (1, 2) in c;\n";
    assert_eq!(type_errors(text), Vec::<String>::new(), "{text}");
}

#[test]
fn an_integer_put_twice_in_atoms_is_data() {
    // A small instance of the benchmark
    // `bench::held_functions::atoms_nested_in_atoms_are_checked_in_linear_time`, whose other
    // programs `a_function_in_atoms_nested_in_atoms_is_refused_by_equality` checks.
    for text in [in_atoms_twice(3, "1"), in_atoms_twice_in_a_function(3, "1")] {
        assert_eq!(type_errors(&text), Vec::<String>::new(), "{text}");
    }
}

/// A choice between two generic functions hashes each one's signature with its needs
/// (`Sig::digest`, which reads every type of a need): an `Index` need (`d[k]`), an `Order`
/// need (`min` with a tuple), an `Into` need (an argument at a tuple parameter) and the
/// chain of calls of an `InDomain` need passed on by a wrapper (`2 ^ k`). Each program is
/// accepted (item TEST-types-unreached-paths).
#[test]
fn a_choice_between_generic_functions_with_needs_is_accepted() {
    for src in [
        "get(positional d, positional k) = d[k];\npick(positional b: bool) = if b { get } else { get };\n",
        "m(positional a) = min(a, (1, 2));\npick(positional b: bool) = if b { m } else { m };\n",
        "g(positional x: (int, int)) = x;\nf(positional y) = g(y);\npick(positional b: bool) = if b { f } else { f };\n",
        "w(positional k) = 2 ^ k;\nv(positional k) = w(k);\nu(positional k) = w(k);\npick(positional b: bool) = if b { v } else { u };\nx = pick(true)(3);\n",
    ] {
        assert_eq!(type_errors(src), Vec::<String>::new(), "{src}");
    }
}

/// A choice between generic functions whose need is of each kind a use of a parameter makes:
/// `group`, `foldl`, `sum`, `++` and `zip`. The two branches' signatures are joined, which
/// makes each need again with its types (`sig_parts` and `Need::map_tys` in zedc-types), and
/// the need still holds at the call through the choice: the call with a list is accepted and
/// the call with a number refused (TEST-types-unreached-paths-2).
#[test]
fn a_choice_between_generic_functions_with_each_kind_of_need_keeps_it() {
    let pick = "pick(positional b: bool) = if b { g } else { g };\n";
    for (def, good, bad) in [
        (
            "g(positional t) = t.group(v -> v);\n",
            "x = pick(true)([1, 2]);\n",
            "x = pick(true)(1);\n",
        ),
        (
            "g(positional t) = t.foldl(0, (a, x) -> a + x);\n",
            "x = pick(true)([1, 2]);\n",
            "x = pick(true)(1);\n",
        ),
        (
            "g(positional t) = sum(t);\n",
            "x = pick(true)([1, 2]);\n",
            "x = pick(true)(1);\n",
        ),
        (
            "g(positional t) = t ++ [1];\n",
            "x = pick(true)([1, 2]);\n",
            "x = pick(true)(1);\n",
        ),
        (
            "g(positional t, positional u) = t.zip(u);\n",
            "x = pick(true)([1], [2]);\n",
            "x = pick(true)(1, [2]);\n",
        ),
    ] {
        let src = format!("{def}{pick}{good}");
        assert_eq!(type_errors(&src), Vec::<String>::new(), "{src}");
        let src = format!("{def}{pick}{bad}");
        assert_eq!(type_errors(&src).len(), 1, "{src}");
    }
}

/// A function that returns a generic function, passed where a function with a function result
/// is expected. With no need on the returned function, its signature fits as written. With a
/// need, the signatures are compared with each solved variable read as its type (`fits_in`
/// under `fits_sig_with`): `2 ^ k` needs `k` in `int[0..]` (an integer power by a negative
/// integer is refused), so it does not fit a result `(k: int) -> int` (item
/// TEST-types-unreached-paths).
#[test]
fn a_returned_generic_function_fits_a_function_result_by_its_needs() {
    for src in [
        "add(positional a, positional b) = a + b;\nf(x: int) = add;\nh(g: (x: int) -> ((positional a: int, positional b: int) -> int)) = 1;\ny = h(g: f);\n",
        "m(positional a, positional b) = min(a, b);\nf(x: int) = m;\nh(g: (x: int) -> ((positional a: int, positional b: int) -> int)) = 1;\ny = h(g: f);\n",
        "w(positional k) = k * k;\nf(x: int) = w;\nh(g: (x: int) -> ((positional k: f64) -> f64)) = 1;\ny = h(g: f);\n",
    ] {
        assert_eq!(type_errors(src), Vec::<String>::new(), "{src}");
    }
    assert_eq!(
        type_errors(
            "w(positional k) = 2 ^ k;\nf(x: int) = w;\nh(g: (x: int) -> ((k: int) -> int)) = 1;\ny = h(g: f);\n"
        ),
        // `positional k` fits the named `(k: int)` (DESIGN.md sec:values_morphisms; row
        // MSG-inner-lambda-unnamed-param-arrow), so the refusal is the need itself.
        ["the function `f` returns takes `k` in int[0..]: `k : int`. [f]"]
    );
}

/// Two operands that may fail at once merge their failures into `#errs`, the set of the
/// distinct ones (DESIGN.md sec:failure), which compares them: a failure whose payload may
/// hold a function is then a use that needs data, reported at its operand. The kernel stops
/// such a run with "`+` given several failures, one of which holds a function, which `#errs`
/// cannot hold". One such operand beside data passes its failure through as it is, and
/// failures whose payloads are data merge.
#[test]
fn failures_holding_functions_that_merge_are_refused() {
    let pick = "g(positional a) = a;\nbox(positional n: int) = if n > 2 { g(#box(scale)) } else \
                { n };\nbag(positional n: int) = if n > 3 { g(#bag(scale)) } else { n };\n";
    let merged = format!("{SCALE}{pick}both(positional n: int) = box(n) + bag(n);\n");
    let held = |at: &str, value: &str| {
        format!(
            "Cannot merge a failure that may hold a function into `#errs`: `{at} : {value}`. \
             [{at}]"
        )
    };
    assert_eq!(
        type_errors(&merged),
        [
            held("box(n)", "#box(int -> int)"),
            held("bag(n)", "#bag(int -> int)")
        ]
    );
    let one = format!("{SCALE}{pick}one(positional n: int) = box(n) + n;\n");
    assert_eq!(type_errors(&one), Vec::<String>::new());
    let data = "g(positional a) = a;\nbox(positional n: int) = if n > 2 { g(#box(1)) } else { n \
                };\nbag(positional n: int) = if n > 3 { g(#bag(2)) } else { n };\nboth(positional \
                n: int) = box(n) + bag(n);\n";
    assert_eq!(type_errors(data), Vec::<String>::new());
    // A chain of three, the small instance of the benchmark
    // `bench::held_functions::many_errors_in_one_expression_have_headlines_of_bounded_length`:
    // each `a(p)` is reported once, and the inner `a(p) + a(p)`, whose failures are theirs,
    // is not reported again with its whole code (FAIL-merge-chain-held-quadratic).
    let chain = "g(positional k: int) = k;\na(positional p: bool) = if p { 1 } else { #bad(g) };\n\
                 x(positional p: bool) = a(p) + a(p) + a(p);\n";
    assert_eq!(
        type_errors(chain),
        [
            held("a(p)", "#bad(int -> int)"),
            held("a(p)", "#bad(int -> int)"),
            held("a(p)", "#bad(int -> int)")
        ]
    );
}

/// PROOF-merge-checked-context: one application merged in one context and not in another. A
/// lambda passed at an intersection is checked at each arrow. At `a1` both `s(p, true)` and
/// `q` may fail, with data, so `s(p, true) + q` merges and its operands are checked; at `a2`
/// only `s(p, true)` may fail, with `#bad(int -> int)`, so `s(p, true) + q` passes that on
/// and the merge with `r`'s `#c` must check it. The record of the merge at `a1`
/// (`Ck::merge_checked`), kept by span alone, skipped that check when `a1` came first, and the
/// program was accepted; with `a2` first, or alone, it was refused. Now the record holds the
/// failures the merge passed on, and the operand is skipped only when its failures are those, so
/// the order of the arrows does not matter.
#[test]
fn a_merge_in_a_lambda_checked_at_two_arrows_is_checked_at_each() {
    let head = "s(positional x, positional k: bool) = if k { 1 } else { #bad(x) };\n";
    let a1 = "(p: int, q: int | #b, r: int) -> int";
    let a2 = "(p: int -> int, q: int, r: int | #c) -> int";
    let lam = "a = both(h: (p, q, r) -> (s(p, true) + q + r) else #b -> 0 else #bad -> 0 else #c -> 0 \
               else #errs -> 0);\n";
    let held = "Cannot merge a failure that may hold a function into `#errs`: `s(p, true) + q : \
                #bad(int -> int)`. [s(p, true) + q]";
    for slot in [
        a2.to_string(),
        format!("({a1}) & ({a2})"),
        format!("({a2}) & ({a1})"),
    ] {
        let src = format!("{head}both(h: {slot}) = 1;\n{lam}");
        assert_eq!(type_errors(&src), [held], "{src}");
    }
    let src = format!("{head}both(h: {a1}) = 1;\n{lam}");
    assert_eq!(type_errors(&src), Vec::<String>::new(), "{src}");
}

/// `w(positional k) = 2 ^ k` fits `(positional k: f64) -> f64` when it is passed itself: at
/// `f64` the power has no domain need. Returned by `f`, the same function is compared with the
/// same signature under `fits_in`'s solved path (crates/zedc-types/src/ty.rs, the
/// `Some(f) => solved = ...` arm), and is rejected: "`f` is `(x: int) -> ((T) -> T for T in
/// int | f32 | f64)`, not `(x: int) -> (f64) -> f64`". `k * k`, which has no need, is accepted
/// both ways. DESIGN.md sec:type_resolution (the paragraph "a function's undeclared parameter
/// is a *class*"): "each call checks the need again on the type the call binds the variable
/// to"; here that type is `f64`, where the need holds, whether `w` is passed itself or
/// returned by `f`, so both are accepted.
#[test]
fn a_returned_power_fits_an_f64_result_as_it_does_when_passed_itself() {
    let direct = "w(positional k) = 2 ^ k;\nh(g: (positional k: f64) -> f64) = 1;\ny = h(g: w);\n";
    assert_eq!(type_errors(direct), Vec::<String>::new(), "{direct}");
    let returned = "w(positional k) = 2 ^ k;\nf(x: int) = w;\nh(g: (x: int) -> ((positional k: f64) -> f64)) = 1;\ny = h(g: f);\n";
    assert_eq!(type_errors(returned), Vec::<String>::new(), "{returned}");
}

/// The neighbors of the case above. At `f32` the need holds as at `f64`, and at `int` it does
/// not, whether `w` is passed itself or returned, and returned one level deeper the same holds:
/// the need is checked at each arrow of the expected type on the types that arrow binds, and a
/// rejection names the returned function by the function that returns it. A returned function
/// with no need fits at every depth as written.
#[test]
fn a_returned_power_is_checked_at_the_type_each_expected_arrow_binds() {
    let accepted = [
        "w(positional k) = 2 ^ k;\nf(x: int) = w;\nh(g: (x: int) -> ((positional k: f32) -> f32)) = 1;\ny = h(g: f);\n",
        "w(positional k) = 2 ^ k;\nf(x: int) = w;\ne(z: int) = f;\nh(g: (z: int) -> ((x: int) -> ((positional k: f64) -> f64))) = 1;\ny = h(g: e);\n",
        "w(positional k) = k * k;\nf(x: int) = w;\ne(z: int) = f;\nh(g: (z: int) -> ((x: int) -> ((positional k: int) -> int))) = 1;\ny = h(g: e);\n",
    ];
    for src in accepted {
        assert_eq!(type_errors(src), Vec::<String>::new(), "{src}");
    }
    let rejected = [
        "w(positional k) = 2 ^ k;\nh(g: (positional k: int) -> int) = 1;\ny = h(g: w);\n",
        "w(positional k) = 2 ^ k;\nf(x: int) = w;\nh(g: (x: int) -> ((positional k: int) -> int)) = 1;\ny = h(g: f);\n",
        "w(positional k) = 2 ^ k;\nf(x: int) = w;\ne(z: int) = f;\nh(g: (z: int) -> ((x: int) -> ((positional k: int) -> int))) = 1;\ny = h(g: e);\n",
    ];
    let named = [
        "`w`",
        "the function `f` returns",
        "the function `e` returns after 2 calls",
    ];
    for (src, who) in rejected.into_iter().zip(named) {
        let at = src
            .rsplit("h(g: ")
            .next()
            .expect("a call of h")
            .trim_end_matches(");\n");
        assert_eq!(
            type_errors(src),
            [format!("{who} takes `k` in int[0..]: `k : int`. [{at}]")],
            "{src}"
        );
    }
}

/// `w(positional k) = 2 ^ k` returned through `n` functions `r1` … `rn`, each returning the one
/// before, and `rn` passed where a function `n` arrows deep with the result
/// `(positional k: c) -> c` is expected.
pub(super) fn returned_n_deep(n: usize, c: &str) -> String {
    let mut text = "w(positional k) = 2 ^ k;\nr1(x: int) = w;\n".to_string();
    text.extend((2..=n).map(|i| format!("r{i}(x: int) = r{};\n", i - 1)));
    let expected = (0..n).fold(format!("(positional k: {c}) -> {c}"), |t, _| {
        format!("(x: int) -> ({t})")
    });
    text + &format!("h(g: {expected}) = 1;\ny = h(g: r{n});\n")
}

/// `w(positional k) = body` returned through `n` arrows of one function
/// `r(x1: int) = (x2: int) -> … -> w` and passed where a function `n` arrows deep with the
/// result `(positional k: c) -> c` is expected. A lambda's parameters are unnamed in its type,
/// so the expected arrows after the first are `(int) -> …`.
pub(super) fn returned_by_lambdas(n: usize, c: &str, body: &str) -> String {
    let lambdas: String = (2..=n).map(|i| format!("(x{i}: int) -> ")).collect();
    let expected = (2..=n).fold(format!("(positional k: {c}) -> {c}"), |t, _| {
        format!("int -> ({t})")
    });
    format!(
        "w(positional k) = {body};\nr(x1: int) = {lambdas}w;\n\
         h(g: (x1: int) -> ({expected})) = 1;\ny = h(g: r);\n"
    )
}

/// A power returned through `n` named functions: accepted at `f64`, and at `int` rejected once,
/// naming the function returned `n` calls deep. Not timed: checking the chain of definitions
/// alone costs the square of `n` (row FAIL-returned-chain-quadratic); the timed form is
/// [`returned_by_lambdas`].
#[test]
fn a_power_returned_a_few_functions_deep_is_checked_at_the_expected_type() {
    for n in 1..=4 {
        assert_eq!(
            type_errors(&returned_n_deep(n, "f64")),
            Vec::<String>::new(),
            "{n}"
        );
        let who = match n {
            1 => "the function `r1` returns".to_string(),
            _ => format!("the function `r{n}` returns after {n} calls"),
        };
        assert_eq!(
            type_errors(&returned_n_deep(n, "int")),
            [format!("{who} takes `k` in int[0..]: `k : int`. [r{n}]")],
            "{n}"
        );
    }
}

/// Small instance of `bench::held_functions::a_power_returned_n_deep_is_checked_in_linear_time`
/// in its lambda form: accepted at `f64`, and at `int` rejected once, naming the function `r`
/// returns after `n` calls.
#[test]
fn a_power_returned_through_a_few_lambdas_is_checked_at_the_expected_type() {
    for n in 1..=4 {
        for body in ["2 ^ k", "k * k"] {
            let src = returned_by_lambdas(n, "f64", body);
            assert_eq!(type_errors(&src), Vec::<String>::new(), "{src}");
        }
        assert_eq!(
            type_errors(&returned_by_lambdas(n, "int", "k * k")),
            Vec::<String>::new()
        );
        let who = match n {
            1 => "the function `r` returns".to_string(),
            _ => format!("the function `r` returns after {n} calls"),
        };
        let src = returned_by_lambdas(n, "int", "2 ^ k");
        assert_eq!(
            type_errors(&src),
            [format!("{who} takes `k` in int[0..]: `k : int`. [r]")],
            "{src}"
        );
    }
}
