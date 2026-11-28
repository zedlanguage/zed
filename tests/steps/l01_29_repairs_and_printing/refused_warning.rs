//! A question the checker refuses in a unit it accepts reaches `zedc` output as a placed
//! warning with its derivation (DESIGN.md L1.39; WARN-refused): on standard error, at the test,
//! read or bound value that asked it, in order of place and then of question, from `zedc run` and
//! `zedc test` alike, the same in a batch as alone, and only for a unit with no rejection.

/// Writes the unit `src` as `file` in test directory `name`, kept apart from the other tests'.
pub(super) fn unit(name: &str, file: &str, src: &str) -> String {
    lazy_equals_eager(src);
    super::widen_test::unit(&format!("refused_{name}"), file, src)
}

/// The diagnostics of `src`: the front end's warnings or rejections, and the warnings of the
/// program `run::load` makes or the reason it does not.
fn diagnostics(src: &str) -> String {
    match zedc::run::load_front(src.as_bytes()) {
        Err(why) => format!("not loaded: {why}"),
        Ok((front, loaded)) => {
            let front = front.map(|(_, _, warnings)| warnings);
            let loaded = loaded.map(|p| p.warnings().to_vec());
            format!("{front:?}\n{loaded:?}")
        }
    }
}

/// FAIL-main-refused-warning-placement: `src` gives the same diagnostics, each warning at the
/// same place, with the checker's scopes lazy, as it makes them, and with every scope eager
/// (`lazy_check::eager`), by the author's rule of 2026-11-28 that lazy and eager give the same
/// result always. Every unit of these tests is checked so ([`unit`], [`solved_for_reads`]).
/// Red on 46be002ec, where a lazy leaf put the question of [`star`] at each read of `a` and an
/// eager one put it at the test.
fn lazy_equals_eager(src: &str) {
    let lazy = diagnostics(src);
    let eager = zedc::store::product::lazy_check::eager(|| diagnostics(src));
    assert_eq!(
        lazy, eager,
        "lazy (left) and eager (right) scopes differ for\n{src}"
    );
}

/// Four conditions on four variables that the checker cannot solve exactly: removing any one
/// variable would leave more conditions than there are (L1.39 "refused questions").
pub(super) const GROWTH: &str = "4 * x - 12 * w - 10 * y - 12 * z + 11 >= 0 && \
                      4 * w + 10 * x - 10 * y - 11 * z - 28 >= 0 && \
                      11 * w + 4 * x - y + 12 * z - 28 >= 0 && \
                      0 - 8 * w - 5 * x + 12 * y - z + 31 >= 0";

/// The last conjunct of [`GROWTH`]: the narrowing by it is the one that asks the question.
pub(super) const LAST: &str = "0 - 8 * w - 5 * x + 12 * y - z + 31 >= 0";

/// [`GROWTH`] with every constant 0: the checker asks for the values of each variable apart,
/// and refuses each.
const GROWTH0: &str = "4 * x - 12 * w - 10 * y - 12 * z >= 0 && \
                       4 * w + 10 * x - 10 * y - 11 * z >= 0 && \
                       11 * w + 4 * x - y + 12 * z >= 0 && \
                       0 - 8 * w - 5 * x + 12 * y - z >= 0";

/// A function `name` that divides by `x` when `test` holds.
fn guarded(name: &str, test: &str) -> String {
    format!("{name}(x: int, y: int, z: int, w: int) = if {test} {{ 100 div x }} else {{ 0 }};\n")
}

/// The unit of the functions `defs`, then a table that passes and an empty `main`.
fn program(defs: &str) -> String {
    format!("{defs}half(positional x) = x div 2 test {{ 10 -> 5, 7 -> 3 }}\nmain() {{\n}}\n")
}

/// `zedc test --addresses <files>`: its status, standard output and standard error.
fn test(files: &[&str]) -> (u8, String, String) {
    let args: Vec<String> = std::iter::once(&"--addresses")
        .chain(files)
        .map(|a| a.to_string())
        .collect();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = zedc::testing::command(&args, &mut out, &mut err);
    (
        status,
        String::from_utf8(out).unwrap(),
        String::from_utf8(err).unwrap(),
    )
}

/// `zedc run <file> <more>` with no input: its status and standard error.
pub(super) fn run(file: &str, more: &[&str]) -> (u8, String) {
    let args: Vec<&str> = ["run", file].iter().chain(more).copied().collect();
    let (mut out, mut err) = (Vec::new(), Vec::new());
    let status = zedc::run::command(&args, &mut "".as_bytes(), &mut out, &mut err);
    (status, String::from_utf8(err).unwrap())
}

/// The first line of each warning in the standard error `err`.
fn firsts(err: &str) -> Vec<&str> {
    err.lines().filter(|l| !l.starts_with(' ')).collect()
}

#[test]
fn a_refused_test_prints_one_placed_warning() {
    let src = program(&guarded("f", GROWTH));
    let file = unit("refused", "one.zed", &src);
    let line = src.lines().next().unwrap();
    let col = line.find(LAST).unwrap() + 1;
    let address = zedc::suppress::InFile::of(file.as_ref())
        .unwrap()
        .address(&zedc::run::load(src.as_bytes()).unwrap().warnings()[0]);
    let conditions = "12 * w + 10 * y + 12 * z <= 4 * x + 11 && \
                      8 * w + 5 * x + z <= 12 * y + 31 && \
                      4 * w + 10 * x >= 10 * y + 11 * z + 28 && \
                      11 * w + 4 * x + 12 * z >= y + 28";
    let carets = format!("{}{}", " ".repeat(col - 1), "^".repeat(LAST.len()));
    let expected = format!(
        "\
{file}:1:{col}: Cannot find exactly which values meet the conditions here.
  [1] 1:{col}: here the conditions `{conditions}` hold
      1 | {line}
        | {carets}
  [2] 1:{col}: the checker could not work out which values each of their variables can take: \
to find whole numbers that meet these conditions, the checker removes one variable at a time, \
putting in place of the conditions on it conditions on the variables left. Here four variables \
or more are left, and removing any one of them would leave more conditions than there are now, \
so the work could grow without end. The checker stopped there, and the bounds that each \
condition gives each variable from the bounds of the others rule out no value: `w`, `x`, `y` \
and `z` may still be any whole number
  [3] 1:{col}: so here each of their variables keeps only those bounds, which may be wider than \
the conditions allow; so the checker may reject or warn about code here that is correct, and it \
does not accept code that is wrong
  [4] 1:{col}: repair: if `w` is meant to take only one value in the conditions, state that \
value, and the checker removes `w` from the question: `w == 0 && {conditions}`, with the value \
in place of `0`
  address: {address}
"
    );
    let (status, out, err) = test(&[&file]);
    assert_eq!(status, 0, "{out}");
    assert_eq!(out, "2 passed, 0 failed, 0 rejection units\n");
    assert_eq!(err, expected);
    assert_eq!(run(&file, &["--addresses"]), (0, err));
    // The warning is suppressed by its address, as every warning is.
    assert_eq!(
        run(&file, &["--suppress", &address.to_string()]),
        (0, String::new())
    );
}

#[test]
fn a_test_asked_only_whether_its_arm_is_reached_prints_its_warning() {
    // No read in either arm needs the scope of the test; the arms differ in type, so the
    // checker asks whether any value reaches `#big`, and that question is refused.
    let src = program(&format!(
        "f(x: int, y: int, z: int, w: int) = if {GROWTH} {{ #big }} else {{ 0 }};\n"
    ));
    let file = unit("reached", "reached.zed", &src);
    let col = src.find(LAST).unwrap() + 1;
    let (status, _, err) = test(&[&file]);
    assert_eq!(status, 0);
    assert_eq!(
        firsts(&err),
        [format!(
            "{file}:1:{col}: Cannot find exactly which values meet the conditions here."
        )]
    );
    assert_eq!(run(&file, &["--addresses"]), (0, err));
}

#[test]
fn a_unit_with_no_refusal_prints_no_warning() {
    // `x >= 1` is a question the checker answers; the repair the warning offers is another.
    let repaired = format!("w == 0 && {GROWTH}");
    for (name, test_) in [("plain", "x >= 1"), ("repaired", repaired.as_str())] {
        let file = unit(
            "none",
            &format!("{name}.zed"),
            &program(&guarded("f", test_)),
        );
        assert_eq!(
            test(&[&file]),
            (
                0,
                "2 passed, 0 failed, 0 rejection units\n".into(),
                String::new()
            ),
            "{name}"
        );
        assert_eq!(run(&file, &[]), (0, String::new()), "{name}");
    }
}

#[test]
fn questions_at_one_place_keep_their_order() {
    // Four questions refused at one conjunct: by the variable each asks for, as `Refused` is
    // ordered, not in the order the solver met them.
    let src = program(&guarded("g", GROWTH0));
    let file = unit("order", "one_place.zed", &src);
    let col = src.find("0 - 8 * w").unwrap() + 1;
    let (status, _, err) = test(&[&file]);
    assert_eq!(status, 0);
    let heads: Vec<String> = ["w", "x", "y", "z"]
        .iter()
        .map(|v| format!("{file}:1:{col}: Cannot find exactly which values `{v}` can take here."))
        .collect();
    assert_eq!(firsts(&err), heads);
    assert_eq!(run(&file, &["--addresses"]), (0, err));
}

#[test]
fn warnings_at_several_places_keep_their_order() {
    // The same question asked by two functions is two warnings, one at each; the second
    // function's come after the first's although its questions sort first.
    let src = program(&format!(
        "{}{}",
        guarded("f", GROWTH),
        guarded("g", GROWTH0)
    ));
    let file = unit("order", "two_places.zed", &src);
    let (status, _, err) = test(&[&file]);
    assert_eq!(status, 0);
    let places: Vec<&str> = firsts(&err)
        .iter()
        .map(|l| l[file.len() + 1..].split(": ").next().unwrap())
        .collect();
    assert_eq!(places, ["1:173", "2:158", "2:158", "2:158", "2:158"]);
    let twice = program(&format!("{}{}", guarded("f", GROWTH), guarded("h", GROWTH)));
    let file = unit("order", "twice.zed", &twice);
    let (_, _, err) = test(&[&file]);
    let places: Vec<&str> = firsts(&err)
        .iter()
        .map(|l| l[file.len() + 1..].split(": ").next().unwrap())
        .collect();
    assert_eq!(places, ["1:173", "2:173"]);
}

#[test]
fn a_batch_prints_what_each_file_prints_alone() {
    let a = unit("batch", "a.zed", &program(&guarded("f", GROWTH)));
    let b = unit("batch", "b.zed", &program(&guarded("f", "x >= 1")));
    let c = unit("batch", "c.zed", &program(&guarded("g", GROWTH0)));
    // A second unit asking `a`'s question, checked after it on the same thread.
    let d = unit("batch", "d.zed", &program(&guarded("k", GROWTH)));
    let files = [&a, &b, &c, &d];
    let alone: String = files.iter().map(|f| test(&[f]).2).collect();
    assert_eq!(firsts(&alone).len(), 6);
    assert_eq!(test(&files.map(String::as_str)).2, alone);
    let reversed: String = files.iter().rev().map(|f| test(&[f]).2).collect();
    let mut back = files;
    back.reverse();
    assert_eq!(test(&back.map(String::as_str)).2, reversed);
}

#[test]
fn a_rejected_unit_prints_no_warning() {
    // The refusal is not reported when the unit does not compile; its rejection is.
    let src = program(&format!(
        "{}same(positional x) = x test {{ 1 -> y }}\n",
        guarded("f", GROWTH)
    ));
    let file = unit("rejected", "rejected.zed", &src);
    let (status, out, err) = test(&[&file]);
    assert_eq!(status, 1);
    assert!(out.contains("`y`"), "{out}");
    assert_eq!(err, "");
}

/// A function `name` of a leaf `a` above four hubs held by [`GROWTH`], whose branch is the lines
/// `body`. The test asks nothing of `a`, so its question about `a` waits until a read of `a` in
/// `body` asks it, and is refused there.
fn star(name: &str, body: &str) -> String {
    format!(
        "{name}(a: int, x: int, y: int, z: int, w: int) =\n  \
         if a - w - x - y - z >= 0 && {GROWTH} {{\n{body}  }} else {{\n    0\n  }};\n"
    )
}

/// The conditions on `a` and its hubs that a read of `a` in a [`star`] branch asks about.
const STAR: &str = "a >= w + x + y + z && 12 * w + 10 * y + 12 * z <= 4 * x + 11 && \
                    8 * w + 5 * x + z <= 12 * y + 31 && 4 * w + 10 * x >= 10 * y + 11 * z + 28 && \
                    11 * w + 4 * x + 12 * z >= y + 28";

/// The warning of [`STAR`] refused at line `line`, column `col` of `file`, under `width` carets.
fn star_warning(file: &str, src: &str, line: usize, col: usize, width: usize, i: usize) -> String {
    let text = src.lines().nth(line - 1).unwrap();
    let carets = format!("{}{}", " ".repeat(col - 1), "^".repeat(width));
    let address = zedc::suppress::InFile::of(file.as_ref())
        .unwrap()
        .address(&zedc::run::load(src.as_bytes()).unwrap().warnings()[i]);
    format!(
        "\
{file}:{line}:{col}: Cannot find exactly which values meet the conditions here.
  [1] {line}:{col}: here the conditions `{STAR}` hold
      {line} | {text}
        | {carets}
  [2] {line}:{col}: the checker could not work out which values each of their variables can take: \
to find whole numbers that meet these conditions, the checker removes one variable at a time, \
putting in place of the conditions on it conditions on the variables left. Here four variables \
or more are left, and removing any one of them would leave more conditions than there are now, \
so the work could grow without end. The checker stopped there, and the bounds that each \
condition gives each variable from the bounds of the others rule out no value: `a`, `w`, `x`, \
`y` and `z` may still be any whole number
  [3] {line}:{col}: so here each of their variables keeps only those bounds, which may be wider \
than the conditions allow; so the checker may reject or warn about code here that is correct, \
and it does not accept code that is wrong
  [4] {line}:{col}: repair: if `a` is meant to take only one value in the conditions, state that \
value, and the checker removes `a` from the question: `a == 0 && {STAR}`, with the value in \
place of `0`
  address: {address}
"
    )
}

/// The place `line:col` of each warning in the standard error `err` of `file`.
fn places<'a>(file: &str, err: &'a str) -> Vec<&'a str> {
    firsts(err)
        .iter()
        .map(|l| l[file.len() + 1..].split(": ").next().unwrap())
        .collect()
}

#[test]
fn a_question_refused_by_a_read_is_placed_at_the_read() {
    // The test's own question about the hubs is refused at its last conjunct; the question
    // about `a`, asked when `100 div a` reads `a`, is refused at that read, not at the test.
    let src = program(&star("f", "    100 div a\n"));
    let file = unit("read", "read.zed", &src);
    let (status, out, err) = test(&[&file]);
    assert_eq!(status, 0, "{out}");
    assert_eq!(out, "2 passed, 0 failed, 0 rejection units\n");
    assert_eq!(places(&file, &err), ["2:165", "3:13"]);
    let read = &err[err.find(&format!("{file}:3:")).unwrap()..];
    assert_eq!(read, star_warning(&file, &src, 3, 13, 1, 1));
    assert_eq!(run(&file, &["--addresses"]), (0, err));
}

#[test]
fn a_question_refused_by_a_bound_value_is_placed_at_the_value() {
    // `b = a * 2` reads `a` to bound `b`; the refusal is at `a * 2`, not at the later read of
    // `b` and not at the test.
    let body = "    {\n      b = a * 2;\n      100 div b\n    }\n";
    let src = program(&star("g", body));
    let file = unit("bound", "bound.zed", &src);
    let (status, out, err) = test(&[&file]);
    assert_eq!(status, 0, "{out}");
    assert_eq!(places(&file, &err), ["2:165", "4:11"]);
    let bound = &err[err.find(&format!("{file}:4:")).unwrap()..];
    assert_eq!(bound, star_warning(&file, &src, 4, 11, "a * 2".len(), 1));
    assert_eq!(run(&file, &["--addresses"]), (0, err));
}

#[test]
fn each_read_and_each_bound_value_has_its_own_warning() {
    // One question asked at several places is one warning at each place, in order of place:
    // two reads on one line, reads in the two arms of an `if`, and two bound values.
    for (name, body, expected) in [
        (
            "two_reads",
            "    100 div a + 100 div a\n",
            &["2:165", "3:13", "3:25"][..],
        ),
        (
            "two_arms",
            "    if x >= 3 { 100 div a } else { 100 div (a + 1) }\n",
            &["2:165", "3:25", "3:44"],
        ),
        (
            "two_values",
            "    {\n      b = a * 2;\n      c = a * 3;\n      100 div b + 100 div c\n    }\n",
            &["2:165", "4:11", "5:11"],
        ),
    ] {
        let file = unit(
            "several",
            &format!("{name}.zed"),
            &program(&star("f", body)),
        );
        let (status, _, err) = test(&[&file]);
        assert_eq!(status, 0, "{name}");
        assert_eq!(places(&file, &err), expected, "{name}");
        assert_eq!(run(&file, &["--addresses"]), (0, err), "{name}");
    }
}

/// One [`star`] function with `n` bound values `b0 = a * 2`, ... and a sum of `n` reads of `a`
/// and one read of each value: `2 n` questions refused in one scope, one at each value and read.
pub(super) fn many_placed_refusals(n: usize) -> String {
    let values: String = (0..n).map(|i| format!("      b{i} = a * 2;\n")).collect();
    let reads: Vec<String> = (0..n)
        .map(|i| format!("100 div b{i}"))
        .chain((0..n).map(|_| "100 div a".to_string()))
        .collect();
    let body = format!("    {{\n{values}      {}\n    }}\n", reads.join(" + "));
    program(&star("f", &body))
}

/// `zedc test` on [`many_placed_refusals`]`(n)` in `file` passes with `2n` placed warnings and
/// one more.
pub(super) fn placed_refusals(file: &str, n: usize) {
    let (status, _, err) = test(&[file]);
    assert_eq!(status, 0);
    assert_eq!(firsts(&err).len(), 2 * n + 1);
}

#[test]
fn many_placed_refusals_each_warned() {
    for n in [1, 3] {
        let file = unit("scale", &format!("placed{n}.zed"), &many_placed_refusals(n));
        placed_refusals(&file, n);
    }
}

/// A unit of `n` functions, each with a test whose question the checker refuses.
pub(super) fn many_refusals(n: usize) -> String {
    program(
        &(0..n)
            .map(|i| guarded(&format!("guard{i}"), GROWTH))
            .collect::<String>(),
    )
}

/// `zedc test` on [`many_refusals`]`(n)` in `file` passes with `n` warnings.
pub(super) fn refusals(file: &str, n: usize) {
    let (status, _, err) = test(&[file]);
    assert_eq!(status, 0);
    assert_eq!(firsts(&err).len(), n);
}

#[test]
fn many_refusals_each_warned() {
    for n in [1, 3] {
        refusals(&unit("scale", &format!("{n}.zed"), &many_refusals(n)), n);
    }
}

/// The systems the checker asks the solver about while it checks [`star`] with `n` reads of
/// `a` in its branch, and the warnings it gives.
fn solved_for_reads(n: usize) -> (u64, usize) {
    let reads = vec!["100 div a"; n].join(" + ");
    let text = program(&star("f", &format!("    {reads}\n")));
    lazy_equals_eager(&text);
    zedc::store::presburger::systems_solved();
    let (info, _) = zed_tests::step_helpers::l01_26_type_resolution::info(&text);
    (
        zedc::store::presburger::systems_solved(),
        info.warnings.len(),
    )
}

#[test]
fn the_reads_of_one_scope_ask_the_solver_each_question_once() {
    // Each read of `a` settles the branch's scope on a copy of it, and so asks the projections
    // of the scope again (PERF-census-resettle-repeats). Within the check of one unit each
    // projection is asked of the solver once (`presburger::ProjectionMemo`), so eight reads ask
    // about the same systems as one. Measured 2026-11-14: 33 systems for one read and for eight;
    // without the memo 53 and 347.
    let (one, w1) = solved_for_reads(1);
    let (eight, w8) = solved_for_reads(8);
    assert_eq!(eight, one, "systems solved for 8 reads against 1 read");
    // An answer looked up still gives its warning at each read: one at the test and one per read.
    assert_eq!((w1, w8), (2, 9));
}

/// The place `line:col` of each warning `zedc::run::load` gives for `src`.
fn load_places(src: &str) -> Vec<String> {
    let program = zedc::run::load(src.as_bytes()).unwrap_or_else(|e| panic!("{e}\n{src}"));
    program
        .warnings()
        .iter()
        .map(|d| format!("{}:{}", d.line, d.col))
        .collect()
}

#[test]
fn a_read_asks_no_question_its_test_did_not_ask() {
    // DESIGN.md 5944 places a question refused by a read of a scope at the read. Since
    // aa28da140 (a leaf is lazy only when nothing reads it) no program on main reaches that
    // clause: the scope a read uses holds every question its test asked, and the binders, calls,
    // quotients and remainders a read brings ask none more (FAIL-main-refused-warning-placement:
    // the m0_12 census and step units place nothing at a read or a bound value). Whether the
    // clause, and the placement at a read and at a bound value in `walk.rs`, go or get a program
    // is SPEC-refused-read-placement-dead. Each read here, under a refused test, has every
    // warning at the test; if a read comes to place a question again, this test names it.
    // Negative control: the same read under a test the checker answers has no warning, so the
    // warnings are the refused test's, not the read's.
    let refused = format!("a - w - x - y - z >= 0 && {GROWTH}");
    for (read, answered) in [
        ("100 div a", "a >= 1"),
        ("100 div a + 100 div a", "a >= 1"),
        ("{ b = a * 2; 100 div b }", "a >= 1"),
        ("100 div (a div 3 + 1)", "a >= 0"),
        ("100 div (a mod 7 + 1)", "a >= 0"),
        ("{ b = a div 3; 100 div (b + 1) }", "a >= 0"),
        ("100 div (x div 3 + 1)", "x >= 0"),
        ("100 div (x mod 5 + 1)", "x >= 0"),
        ("100 div (a - w - x - y - z + 1)", "a - w - x - y - z >= 0"),
    ] {
        let unit = |test: &str| {
            program(&format!(
                "f(a: int, x: int, y: int, z: int, w: int) = if {test} {{ {read} }} else {{ 0 }};\n"
            ))
        };
        let src = unit(&refused);
        lazy_equals_eager(&src);
        let at = format!("1:{}", src.find(LAST).unwrap() + 1);
        let places = load_places(&src);
        assert!(!places.is_empty(), "{read}: the refused test warns");
        assert!(
            places.iter().all(|p| *p == at),
            "{read}: {places:?}, not all at {at}"
        );
        let control = unit(answered);
        lazy_equals_eager(&control);
        assert_eq!(
            load_places(&control),
            Vec::<String>::new(),
            "{read} under {answered}"
        );
    }
}

#[test]
fn the_eager_switch_makes_every_scope_eager() {
    // Control for the lazy-against-eager comparisons above and in m0_12: they compare two
    // different checks only if `lazy_check::eager` keeps `Scope::lazy` from making a scope lazy.
    use zedc::store::product::Scope;
    assert!(Scope::new([]).lazy().is_lazy());
    assert!(!zedc::store::product::lazy_check::eager(|| Scope::new([])
        .lazy()
        .is_lazy()));
    // The switch is undone when the closure returns.
    assert!(Scope::new([]).lazy().is_lazy());
}
