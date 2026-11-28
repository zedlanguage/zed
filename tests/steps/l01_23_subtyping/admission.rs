//! The admission check on the named groups of cross-review X14 (wt/xs-cmp/logs/named.txt):
//! a group is accepted only in a form whose emptiness is monotone in the emptiness of its
//! members. The check is sufficient, not necessary: `M6` and `W_andTop` are monotone but
//! rejected, a refusal X14 leaves as known, so their messages say the type is outside the form
//! the checker accepts and never that it is not monotone (item GROUP-admit-msg).
//! `M` is a morphism type with guarantee, permission and value type, `A` a meet, `D` a
//! difference, `T` a pair and `U` a union; `R0` and `R1` are the group's definitions.

use zed_kernel::types::rec::{Def, Expr, Group};
use zed_kernel::types::{Type, Verdict};
use zedc::lex::lex_fence;
use zedc::parse::{TOP, parse};

fn r(i: usize) -> Expr {
    Expr::Ref(i, vec![])
}

fn int() -> Expr {
    Expr::Type(Type::int())
}

fn empty() -> Expr {
    Expr::Type(Type::empty())
}

fn top() -> Expr {
    Expr::Type(Type::top())
}

fn m(l: Expr, u: Expr, v: Expr) -> Expr {
    Expr::Morphism(Box::new(l), Box::new(u), Box::new(v))
}

fn and(a: Expr, b: Expr) -> Expr {
    Expr::And(vec![a, b])
}

fn diff(a: Expr, b: Expr) -> Expr {
    Expr::Diff(Box::new(a), Box::new(b))
}

fn pair(a: Expr, b: Expr) -> Expr {
    Expr::Tuple(vec![a, b])
}

fn accepted(bodies: Vec<Expr>) -> bool {
    let defs = bodies
        .into_iter()
        .enumerate()
        .map(|(i, body)| Def {
            name: format!("R{i}"),
            params: vec![],
            body,
        })
        .collect();
    Group::new(defs).is_ok()
}

#[test]
fn the_named_groups() {
    let f = || m(empty(), empty(), int());
    let cases: Vec<(&str, Vec<Expr>, bool)> = vec![
        ("M0", vec![m(empty(), r(0), r(0))], true),
        ("M1", vec![m(r(0), empty(), int())], false),
        ("M2", vec![and(m(r(0), r(0), int()), f())], false),
        (
            "M3",
            vec![diff(
                m(r(0), r(0), int()),
                diff(m(empty(), top(), int()), f()),
            )],
            false,
        ),
        (
            "M4",
            vec![pair(int(), and(m(r(0), r(0), int()), f()))],
            false,
        ),
        ("M5", vec![m(f(), m(r(0), r(0), int()), int())], false),
        ("M6", vec![m(m(r(0), r(0), int()), empty(), int())], false),
        (
            "M7",
            vec![Expr::Union(vec![int(), pair(int(), r(0))])],
            true,
        ),
        (
            "M5_ref",
            vec![m(r(1), r(1), int()), pair(int(), and(r(0), f()))],
            false,
        ),
        ("M6_dom", vec![m(f(), m(r(0), r(0), int()), int())], false),
        ("CodexXY", vec![and(r(1), f()), m(r(0), r(0), int())], false),
        ("W", vec![m(r(0), r(0), int())], true),
        ("W_and", vec![m(r(0), r(0), int()), and(r(0), f())], false),
        ("W_andTop", vec![and(m(r(0), r(0), int()), top())], false),
    ];
    for (name, bodies, ok) in cases {
        assert_eq!(accepted(bodies), ok, "{name}");
    }
}

/// The member of a group that is a morphism type whose guarantee and permission are closed and
/// whose value type is the member: the group's system reads the morphism by its bounds alone
/// (TEST-kernel-unreached-paths-14: no test had a guarantee outside its permission there).
/// `R0 = M(top, int, R0)` promises every key and permits only integers, so it has no value;
/// the control `R0 = M(empty, int, R0)` promises none, and the empty morphism is one.
#[test]
fn a_morphism_promising_more_than_it_permits_is_empty_in_a_group() {
    let member = |l: Expr| {
        let defs = vec![Def {
            name: "R0".into(),
            params: vec![],
            body: m(l, int(), r(0)),
        }];
        Group::new(defs).unwrap().instance(vec![]).pop().unwrap()
    };
    Type::forget_emptiness();
    assert_eq!(member(top()).verdict(), Verdict::Empty);
    Type::forget_emptiness();
    assert_eq!(member(empty()).verdict(), Verdict::Inhabited);
}

/// The member `R0` of the group whose one definition is `body`, its verdict read fresh.
fn verdict_of(body: Expr) -> Verdict {
    let defs = vec![Def {
        name: "R0".into(),
        params: vec![],
        body,
    }];
    let t = Group::new(defs).unwrap().instance(vec![]).pop().unwrap();
    Type::forget_emptiness();
    t.verdict()
}

fn union(xs: Vec<Expr>) -> Expr {
    Expr::Union(xs)
}

/// A value type that holds the guarantee as written leaves the morphism type inhabited
/// whatever the guarantee is, so the group cannot flip and is accepted (plan row
/// GROUP-admit-precision): `U = (U) -> U` holds the identity on `U`, and an arm of the
/// guarantee may stand anywhere among the value type's arms. A guarantee arm the value type
/// does not write is still refused: in `(U | int) -> U` the value type need not hold `int`.
#[test]
fn a_value_type_holding_the_guarantee_is_accepted() {
    assert_eq!(verdict_of(m(r(0), r(0), r(0))), Verdict::Inhabited);
    let l = || union(vec![r(0), int()]);
    assert_eq!(
        verdict_of(m(
            l(),
            l(),
            union(vec![Expr::Type(Type::string()), int(), r(0)])
        )),
        Verdict::Inhabited
    );
    assert!(accepted(vec![m(r(0), r(0), union(vec![r(0), int()]))]));
    assert!(!accepted(vec![m(l(), l(), r(0))]));
}

/// A value type inhabited wherever the guarantee is leaves the morphism type inhabited too
/// (`rec::holds`, plan row GROUP-admit-precision): a value of `U` gives one of `(int, U)`, of
/// `int -> U` (a constant morphism) and of `U | #b`, and a value of `(U, int)` gives one of `U`.
/// Each such group is accepted and its member inhabited. A value type that needs a part the
/// guarantee does not give is still refused: in `U -> (int, W)` with `W = (int, W)` empty, `U`
/// holds a value exactly when it holds none.
#[test]
fn a_value_type_inhabited_wherever_the_guarantee_is_accepted() {
    let b = || Expr::Type(Type::atom("b"));
    let bodies = [
        m(r(0), r(0), pair(int(), r(0))),
        m(r(0), r(0), m(int(), int(), r(0))),
        m(
            r(0),
            r(0),
            pair(union(vec![r(0), b()]), atom("c", vec![r(0)])),
        ),
        m(pair(r(0), int()), pair(r(0), int()), r(0)),
    ];
    for body in bodies {
        assert!(accepted(vec![body.clone()]), "{body:?}");
        assert_eq!(verdict_of(body), Verdict::Inhabited);
    }
    assert!(!accepted(vec![
        m(r(0), r(0), pair(int(), r(1))),
        pair(int(), r(1))
    ]));
    assert!(!accepted(vec![m(r(0), r(0), pair(int(), not(r(0))))]));
    assert!(!accepted(vec![m(
        union(vec![r(0), int()]),
        union(vec![r(0), int()]),
        pair(int(), r(0))
    )]));
}

/// A value type that is a morphism type inhabited whatever its guarantee is (`rec::holds`,
/// steps 3 and 4, plan row GROUP-admit-precision): `U -> (U -> _)` holds the constant morphism
/// into `_` at any `U`, `U -> (U -> U)` the identity, and `U -> (empty .. _ -> U)` the morphism
/// with no key. Each is accepted and its member inhabited. A morphism value type whose own value
/// type is empty is still refused: `U = U -> (U -> empty)` holds a value exactly when `U` is
/// empty, so it flips.
#[test]
fn a_value_type_morphism_inhabited_whatever_its_guarantee_is_accepted() {
    let bodies = [
        m(r(0), r(0), m(r(0), r(0), top())),
        m(r(0), r(0), m(r(0), r(0), r(0))),
        m(r(0), r(0), m(empty(), top(), r(0))),
        m(
            r(0),
            r(0),
            pair(int(), m(pair(r(0), int()), pair(r(0), int()), int())),
        ),
    ];
    for body in bodies {
        assert!(accepted(vec![body.clone()]), "{body:?}");
        assert_eq!(verdict_of(body), Verdict::Inhabited);
    }
    assert!(!accepted(vec![m(r(0), r(0), m(r(0), r(0), empty()))]));
    assert!(!accepted(vec![m(r(0), r(0), m(r(0), top(), r(0)))]));
}

/// A permission that mentions the group below a closed guarantee: `R = (int .. R -> int)`
/// promises every integer key and permits only keys in `R`, which holds morphisms alone, so
/// no morphism has those bounds and `R` is empty. The group's system read such a morphism by
/// its value type alone and called it inhabited (plan row GROUP-admit-precision). With the
/// guarantee empty, `(empty .. R -> R)`, the empty morphism is a value.
#[test]
fn a_recursive_permission_below_a_closed_guarantee_is_empty() {
    assert_eq!(verdict_of(m(int(), r(0), int())), Verdict::Empty);
    assert_eq!(verdict_of(m(empty(), r(0), r(0))), Verdict::Inhabited);
}

#[test]
fn a_rejection_names_its_cause() {
    let defs = vec![
        Def {
            name: "R0".into(),
            params: vec![],
            body: m(r(1), r(1), int()),
        },
        Def {
            name: "R1".into(),
            params: vec![],
            body: pair(int(), and(r(0), m(empty(), empty(), int()))),
        },
    ];
    let e = Group::new(defs).unwrap_err();
    assert_eq!(e.def, 0);
    assert_eq!(
        e.message,
        format!(
            "the type `R0` is outside the form the checker accepts: a recursive occurrence \
             stands in the guarantee of `R1 -> int`, in `R0`, which is narrowed where it is \
             named: `R0` is named in `R1`, under `&` in `R0 & (Never -> int)`{SUFFICIENT}"
        )
    );
}

/// The sentence every refusal of the admission check ends with.
const SUFFICIENT: &str = "; the check is sufficient, not necessary, so a type it refuses may \
                          still be monotone in emptiness. To repair it, write the type so \
                          that no recursive occurrence stands there; one inside a tuple, an \
                          atom's payload, a union or a function's value type is always \
                          accepted";

/// The rejection of the group of `bodies`, named by `names`, each taking `params`.
fn refusal(names: &[&str], params: &[&str], bodies: Vec<Expr>) -> String {
    let defs = bodies
        .into_iter()
        .zip(names)
        .map(|(body, name)| Def {
            name: (*name).into(),
            params: params.iter().map(|p| (*p).into()).collect(),
            body,
        })
        .collect();
    Group::new(defs).unwrap_err().message
}

fn atom(name: &str, items: Vec<Expr>) -> Expr {
    Expr::Atom(name.into(), items)
}

fn not(a: Expr) -> Expr {
    Expr::Not(Box::new(a))
}

/// One refusal per arm of the admission check, each naming its reason and the expression where
/// it holds, in types a user can write back; a definition narrowed where it is named also gets
/// the definitions it is named through.
fn arms() -> Vec<(&'static str, String, String)> {
    let f = || m(empty(), empty(), int());
    let p = || Expr::Param(0);
    let h = || Expr::Ref(0, vec![p()]);
    let ab = and(Expr::Type(Type::atom("a")), Expr::Type(Type::atom("b")));
    let outside = |name: &str, why: &str| {
        format!("the type `{name}` is outside the form the checker accepts: {why}{SUFFICIENT}")
    };
    vec![
        (
            "complement",
            refusal(&["N"], &[], vec![atom("a", vec![not(r(0))])]),
            outside(
                "N",
                "a recursive occurrence stands under a complement, in `!N`, which is not \
                 monotone in `N`: a larger `N` gives a smaller `!N`",
            ),
        ),
        (
            "right of \\",
            refusal(&["N"], &[], vec![diff(int(), atom("b", vec![r(0)]))]),
            outside(
                "N",
                "a recursive occurrence stands to the right of `\\`, in `int \\ #b(N)`, which \
                 is not monotone in `#b(N)`: a larger `#b(N)` gives a smaller `int \\ #b(N)`",
            ),
        ),
        (
            "value type mentions the group",
            // `W` is empty, so `U` holds a value exactly when it holds none: it flips.
            refusal(
                &["U", "W"],
                &[],
                vec![m(r(0), r(0), pair(int(), r(1))), pair(int(), r(1))],
            ),
            outside(
                "U",
                "a recursive occurrence stands in the guarantee of `U -> (int, W)`, whose \
                 value type `(int, W)` mentions the group",
            ),
        ),
        (
            "value type shrinks as a parameter grows",
            refusal(&["H"], &["A"], vec![m(h(), h(), diff(int(), p()))]),
            outside(
                "H",
                "a recursive occurrence stands in the guarantee of `H(A) -> int \\ A`, whose \
                 value type `int \\ A` has a parameter under a complement, to the right of \
                 `\\` or in a guarantee, where a larger argument gives a smaller type, so it \
                 may be empty",
            ),
        ),
        (
            "value type empty",
            refusal(&["T"], &[], vec![m(r(0), r(0), ab)]),
            outside(
                "T",
                "a recursive occurrence stands in the guarantee of `T -> #a & #b`, whose \
                 value type `#a & #b` is empty",
            ),
        ),
        (
            "value type empty at empty parameters",
            refusal(&["F"], &["A"], vec![m(h(), h(), p())]),
            outside(
                "F",
                "a recursive occurrence stands in the guarantee of `F(A) -> A`, whose value \
                 type `A` is empty when every parameter is `empty`",
            ),
        ),
        (
            "guarantee and permission differ",
            refusal(&["M6"], &[], vec![m(m(r(0), r(0), int()), empty(), int())]),
            outside(
                "M6",
                "a recursive occurrence stands in the guarantee of `(M6 -> int) .. Never -> \
                 int`, whose guarantee `M6 -> int` and permission `Never` differ",
            ),
        ),
        (
            "under &",
            refusal(&["W_andTop"], &[], vec![and(m(r(0), r(0), int()), top())]),
            outside(
                "W_andTop",
                "a recursive occurrence stands in the guarantee of `W_andTop -> int`, which \
                 stands under `&` in `(W_andTop -> int) & _`",
            ),
        ),
        (
            "in an operand of \\",
            refusal(&["W"], &[], vec![diff(m(r(0), r(0), int()), f())]),
            outside(
                "W",
                "a recursive occurrence stands in the guarantee of `W -> int`, which stands \
                 in an operand of `\\` in `(W -> int) \\ (Never -> int)`",
            ),
        ),
        (
            "in differing domain bounds",
            refusal(&["M5"], &[], vec![m(f(), m(r(0), r(0), int()), int())]),
            outside(
                "M5",
                "a recursive occurrence stands in the guarantee of `M5 -> int`, which stands \
                 in the domain bounds of `(Never -> int) .. (M5 -> int) -> int`, which differ",
            ),
        ),
        (
            "named under & through two definitions",
            refusal(
                &["A", "B", "C"],
                &[],
                vec![m(r(1), r(1), int()), pair(int(), r(0)), and(r(1), f())],
            ),
            outside(
                "A",
                "a recursive occurrence stands in the guarantee of `B -> int`, in `A`, which \
                 is narrowed where it is named: `A` is named in `B`; `B` is named in `C`, under \
                 `&` in `B & (Never -> int)`",
            ),
        ),
    ]
}

#[test]
fn each_arm_names_its_reason() {
    for (arm, got, expected) in arms() {
        assert_eq!(got, expected, "{arm}");
    }
}

/// "Not monotone" is said only where it is proved: of a complement and of the right of `\`,
/// each not monotone in its operand. `M6` and `W_andTop` are monotone (X14,
/// wt/xs-cmp/logs/admit_named.log) and are refused without it.
#[test]
fn not_monotone_only_where_proved() {
    for (arm, got, _) in arms() {
        let proved = matches!(arm, "complement" | "right of \\");
        assert_eq!(got.contains("not monotone"), proved, "{arm}: {got}");
        assert!(
            !got.contains("is not monotone in emptiness"),
            "{arm}: {got}"
        );
    }
}

/// The admission of the one-parameter group `body`, named `name` with parameter `A`: `Ok` when
/// accepted, else the refusal's message.
fn admitted_with_param(name: &str, body: Expr) -> Result<(), String> {
    Group::new(vec![Def {
        name: name.into(),
        params: vec!["A".into()],
        body,
    }])
    .map(|_| ())
    .map_err(|e| e.message)
}

/// A parameter in the guarantee of a morphism type shrinks that type as the argument grows:
/// `(A) -> V` with `V` empty holds a value only when `A` is empty. So a value type with a
/// parameter in a guarantee may be empty at a larger argument though it is inhabited at
/// `empty`, and the group's emptiness can flip. `T(empty)` holds the empty morphism in
/// `(empty) -> !_` while `T(int)`'s `(int) -> !_` is empty (FIX-shrinks-guarantee-param,
/// cross-review XR-group-admit-precision-plan round 1, META1 D0: Claude B-2's two texts and
/// Gemini's two `F(A)` texts, all admitted at e2e01f05f; Gemini computed `F(empty)` Inhabited
/// and `F(int)` Refused(NoWitness) for the first).
#[test]
fn a_parameter_in_a_guarantee_of_the_value_type_is_refused() {
    let p = || Expr::Param(0);
    let h = || Expr::Ref(0, vec![p()]);
    let ab = || and(Expr::Type(Type::atom("a")), Expr::Type(Type::atom("b")));
    let none = || not(top());
    let cases = [
        // type T(P) = (T(P)) -> ((P) -> !_)
        ("T", m(h(), h(), m(p(), p(), none()))),
        // type T(P) = (T(P)) -> (((P) -> !_) | (T(P), !_))
        (
            "T",
            m(
                h(),
                h(),
                union(vec![m(p(), p(), none()), pair(h(), none())]),
            ),
        ),
        // type F(A) = (F(A)) -> ((A) -> (#a & #b))
        ("F", m(h(), h(), m(p(), p(), ab()))),
        // type F(A) = (F(A)) -> ((A) -> ((#a & #b), F(A)))
        ("F", m(h(), h(), m(p(), p(), pair(ab(), h())))),
    ];
    let wrong: Vec<String> = cases
        .into_iter()
        .enumerate()
        .filter_map(|(i, (name, body))| match admitted_with_param(name, body) {
            Ok(()) => Some(format!("case {i}: admitted")),
            Err(got) if got.contains("in a guarantee") || got.contains("mentions the group") => {
                None
            }
            Err(got) => Some(format!("case {i}: {got}")),
        })
        .collect();
    assert!(wrong.is_empty(), "{wrong:#?}");
    // Control: a parameter in a union of the value type, inhabited at every argument, stays
    // accepted.
    assert_eq!(
        admitted_with_param("G", m(h(), h(), union(vec![p(), int()]))),
        Ok(())
    );
}

/// The closed value type of cross-review XR-group-admit-precision-plan round 1, Codex Q2:
/// `type R(A) = (R(A)) -> ((A) -> empty)` names no member in its value type, so only the
/// parameter walk can refuse it; `R(int)` holds no value while `R(empty)` does. Codex named
/// the closed-value path and its `holds` callback: `holds` (types.rs) reads a part of the
/// value type that names no member through that callback, which is `value_flaw` and so
/// `shrinks`; its other routes (`covers`, a class forced by the guarantee, an empty
/// guarantee) give a value of `l -> v` at every argument, so the one arm in `shrinks` closes
/// this case too (red without it, 2026-11-28). Codex's form with the member,
/// `(R(A)) -> ((A) -> (empty, R(A)))`, is refused as "mentions the group" with or without it.
#[test]
fn a_closed_value_type_with_a_parameter_in_a_guarantee_is_refused() {
    let p = || Expr::Param(0);
    let h = || Expr::Ref(0, vec![p()]);
    let got = admitted_with_param("R", m(h(), h(), m(p(), p(), empty())));
    assert!(
        got.as_ref().is_err_and(|g| g.contains("in a guarantee")),
        "{got:?}"
    );
}

/// `D0 = (D1) -> int`, each `Di = (int, D(i-1))`, and the last `(int, D(n-2) & ((empty) ->
/// int))`: `D0` is narrowed through the `n - 1` definitions after it, each named in the
/// next.
fn chain(n: usize) -> Vec<Def> {
    let f = || m(empty(), empty(), int());
    (0..n)
        .map(|i| Def {
            name: format!("D{i}"),
            params: vec![],
            body: match i {
                0 => m(r(1), r(1), int()),
                _ if i + 1 == n => pair(int(), and(r(i - 1), f())),
                _ => pair(int(), r(i - 1)),
            },
        })
        .collect()
}

#[test]
fn a_refusal_names_the_whole_path() {
    let message = Group::new(chain(4)).unwrap_err().message;
    assert_eq!(
        message,
        format!(
            "the type `D0` is outside the form the checker accepts: a recursive occurrence \
             stands in the guarantee of `D1 -> int`, in `D0`, which is narrowed where it is \
             named: `D0` is named in `D1`; `D1` is named in `D2`; `D2` is named in `D3`, under \
             `&` in `D2 & (Never -> int)`{SUFFICIENT}"
        )
    );
}

/// The one-definition group `name(a) = body` at the argument `arg`.
fn instance(name: &str, body: Expr, arg: Type) -> Type {
    let def = Def {
        name: name.into(),
        params: vec!["a".into()],
        body,
    };
    Group::new(vec![def]).unwrap().instance(vec![arg]).remove(0)
}

/// `#nil | #c(a, N(a))`.
fn list_body() -> Expr {
    let tail = Expr::Ref(0, vec![Expr::Param(0)]);
    Expr::Union(vec![
        Expr::Type(Type::atom("nil")),
        atom("c", vec![Expr::Param(0), tail]),
    ])
}

/// `() | (a, N(a))`.
fn seq_body() -> Expr {
    let tail = Expr::Ref(0, vec![Expr::Param(0)]);
    Expr::Union(vec![
        Expr::Type(Type::tuple(vec![])),
        pair(Expr::Param(0), tail),
    ])
}

/// `#nil | #c(a, (a, N(a)))`: the pair is a part of the group, kept unevaluated.
fn nested_body() -> Expr {
    let tail = Expr::Ref(0, vec![Expr::Param(0)]);
    Expr::Union(vec![
        Expr::Type(Type::atom("nil")),
        atom("c", vec![Expr::Param(0), pair(Expr::Param(0), tail)]),
    ])
}

/// Item PRINT-fmt-audit: a refused group writes each type its definitions hold in the surface
/// syntax, a recursive type by its group's name (`Type::surface_by_name`), its arguments and
/// the parts of the group in the surface syntax too; a part used twice or more in the quoted
/// expression gets a definition placed before the whole expression. Before, a type that needed
/// a definition of its own was written in the kernel's internal prefix form, which no program
/// can contain:
///
/// - `L(int | #x)` was `L((| int #x))`
/// - `L(int ->? int)` was `L((->? int int))`
/// - `(Part1, Part1)` with `type Part1 = int | #x;` was `(tuple (| int #x) (| int #x))`
/// - `#c(int, _) & #c(Part1, L(Part1))` with the same `Part1` was
///   `(#c (& (tuple (| int #x) L((| int #x))) (tuple int _)))`
/// - `#w() | #w(int, P(int))` was `(#w (| (tuple) (tuple int P(int))))`
/// - `#c(int, _) & #c(int, M(int))` was `(#c (& (tuple int M(int)) (tuple int _)))`
/// - `Q(int | #x)` was `Q((| int #x))`
/// - `#c(int, _) & #c(Part1, (Part1, Q(Part1)))` with the same `Part1` was
///   `(#c (& (tuple (| int #x) ((| int #x), Q((| int #x)))) (tuple int _)))`
///
/// `int | (int ->? int)`, `M(int)` and `P(int)` were written so before too. `Part1` is declared on
/// a line of its own under the sentence, after a line that says what it stands for, as in a
/// checker's message (DESIGN sec:diagnostics). Each text parses as
/// a type and each definition as one; that the printer's text reads back as the same type is
/// tested at the printer (l01_22 `surface`).
#[test]
fn a_refused_group_writes_the_types_it_holds_as_a_program_would() {
    let int_or_x = &Type::int() | &Type::atom("x");
    let partial = Type::morphism(Type::empty(), Type::int(), Type::int());
    let l = instance("L", list_body(), int_or_x.clone());
    let m = instance("M", list_body(), Type::int());
    let p = instance("P", seq_body(), Type::int());
    let q = instance("Q", nested_body(), int_or_x.clone());
    let c_int = Type::atom_with("c", &Type::tuple(vec![Type::int(), Type::top()]));
    let t1 = "type Part1 = int | #x;";
    // Each type, the definitions declared under the sentence, its text, and whether the text stands
    // unparenthesized on the left of `\`.
    for (t, defs, text, primary) in [
        (l.clone(), "", "L(int | #x)", true),
        (
            instance("L", list_body(), partial.clone()),
            "",
            "L(int ->? int)",
            true,
        ),
        (
            Type::tuple(vec![int_or_x.clone(), int_or_x.clone()]),
            t1,
            "(Part1, Part1)",
            true,
        ),
        (&l & &c_int, t1, "#c(int, _) & #c(Part1, L(Part1))", false),
        (&Type::int() | &partial, "", "int | (int ->? int)", false),
        (
            Type::atom_with("w", &p),
            "",
            "#w() | #w(int, P(int))",
            false,
        ),
        (m.clone(), "", "M(int)", true),
        (&m & &c_int, "", "#c(int, _) & #c(int, M(int))", false),
        (p, "", "P(int)", true),
        (q.clone(), "", "Q(int | #x)", true),
        (
            &q & &c_int,
            t1,
            "#c(int, _) & #c(Part1, (Part1, Q(Part1)))",
            false,
        ),
    ] {
        let message = refusal(
            &["N"],
            &[],
            vec![diff(Expr::Type(t.clone()), atom("b", vec![r(0)]))],
        );
        let left = match primary {
            true => text.to_string(),
            false => format!("({text})"),
        };
        assert!(
            message.contains(&format!("in `{left} \\ #b(N)`")),
            "{text}: {message}"
        );
        let under = match defs.is_empty() {
            true => String::new(),
            false => format!("\n  Part1 stands for a part written more than once:\n    {defs}"),
        };
        assert!(
            message.ends_with(&under)
                && message.matches("stands for").count() == usize::from(!defs.is_empty()),
            "{text}: {message}"
        );
        let tokens = lex_fence(text).unwrap();
        parse(text, &tokens, "Type", TOP).unwrap_or_else(|e| panic!("{text}: {e:?}"));
        if !defs.is_empty() {
            let tokens = lex_fence(defs).unwrap();
            parse(defs, &tokens, "Unit", TOP).unwrap_or_else(|e| panic!("{defs}: {e:?}"));
        }
        // A text with declarations that names no group reads back, after them, as the type.
        // (A function type reads back as the checker's own function type, not as the kernel's
        // set, so `int | (int ->? int)` is left to l01_22 `kinds`.)
        if !defs.is_empty() && !text.contains(['L', 'M', 'P', 'Q']) {
            let back = zedc::check::read::parse_type(&format!("{defs}\n{text}"))
                .unwrap_or_else(|e| panic!("{text}: {e}"));
            let t = zedc::check::ty::Ty::set(t);
            assert!(back.subtype(&t) && t.subtype(&back), "{text}");
        }
    }
}

/// The admission of the group of `bodies`, its definitions `R0`, `R1`, ... each taking `params`:
/// `Ok` when accepted, else the refusal's message.
fn admission(params: &[&str], bodies: Vec<Expr>) -> Result<(), String> {
    let defs = bodies
        .into_iter()
        .enumerate()
        .map(|(i, body)| Def {
            name: format!("R{i}"),
            params: params.iter().map(|p| (*p).into()).collect(),
            body,
        })
        .collect();
    Group::new(defs).map(|_| ()).map_err(|e| e.message)
}

/// Groups with no consistent emptiness, each next to an arm proposed in plan row
/// GROUP-admit-more-arms (cross-review XR-group-admit-precision-plan round 1, META1 D7), so
/// each must stay refused when that arm lands. With `!_` the empty type, `(X) -> !_` holds a
/// value exactly when `X` is empty, so a member equal to it, or equal to it at some argument,
/// is empty exactly when it is inhabited.
/// - Dead forms (Gemini Q5a, Codex): `E & !_`, `E \ _` and `empty \ E` are empty at every
///   valuation and may be read as `empty`; `E & A` and `E \ A` with a parameter `A` are not
///   dead, and at `A = _` (or `A = empty`) `R0(A) = ((R0(A)) -> !_) & A` (or `\ A`) is
///   `R0 = (R0) -> !_`. In `R0 = ((empty) -> int) \ ((R0) -> int)` the left of `\` is not
///   empty: both `R0 = empty` and `R0` holding the one function of empty domain are
///   consistent, so the verdict would depend on the fixed point chosen (Codex's
///   `W = empty \ ((W) -> int)` with its left empty).
/// - A closed empty value type below an always inhabited guarantee (Gemini Q5c): in
///   `R1 = (R0) -> !_` with `R0 = (R0, R0) | R1`, the guarantee `R0` is not always inhabited:
///   with `R1` empty, `R0` is the least set equal to `(R0, R0)`, empty, so `R1` is inhabited,
///   and with `R1` inhabited so is `R0`, so `R1` is empty. `R0 = (R0) -> !_` is the one-member
///   form.
/// - Members on no cycle as constants (Claude N-9): `R1` is on no cycle in each of
///   `R1(A) = !A` and `R1(A) = (A) -> !_`, yet at `A = _` each is empty, so
///   `R0(A) = (R0(A)) -> R1(A)` is `R0 = (R0) -> !_` there. Reading `R1` as a constant is sound
///   only if its argument's place in `R1`'s body is walked too: the parameter walk
///   (`shrinks`) must follow such a reference into the body, which it does not do today.
#[test]
fn paradoxes_next_to_the_proposed_arms_stay_refused() {
    let p = || Expr::Param(0);
    let h = |i: usize| Expr::Ref(i, vec![p()]);
    let none = || not(top());
    let cases: Vec<(&str, &[&str], Vec<Expr>)> = vec![
        (
            "dead form: & A",
            &["A"],
            vec![and(m(h(0), h(0), none()), p())],
        ),
        (
            "dead form: \\ A",
            &["A"],
            vec![diff(m(h(0), h(0), none()), p())],
        ),
        (
            "dead form: a left of `\\` that is not empty",
            &[],
            vec![diff(m(empty(), empty(), int()), m(r(0), r(0), int()))],
        ),
        (
            "closed empty value: one member",
            &[],
            vec![m(r(0), r(0), none())],
        ),
        (
            "closed empty value: guarantee not always inhabited",
            &[],
            vec![union(vec![pair(r(0), r(0)), r(1)]), m(r(0), r(0), none())],
        ),
        (
            "member on no cycle: complement",
            &["A"],
            vec![m(h(0), h(0), h(1)), not(p())],
        ),
        (
            "member on no cycle: guarantee",
            &["A"],
            vec![m(h(0), h(0), h(1)), m(p(), p(), none())],
        ),
    ];
    let admitted: Vec<&str> = cases
        .into_iter()
        .filter(|(_, params, bodies)| admission(params, bodies.clone()).is_ok())
        .map(|(name, _, _)| name)
        .collect();
    assert!(admitted.is_empty(), "admitted: {admitted:?}");
}

mod bench;
