//! Item REFUSAL-census-now: the refusals of the checker on today's corpus, counted. Each
//! program of the corpus is loaded through [`zedc::run::load`], and each of its diagnostics
//! that is a refusal (module `kinds`) is listed with the program, the site, the kind and the
//! reason. The lists are snapshots, so a refusal that appears or disappears fails its test.
//!
//! The corpus: every enabled fence of the spec, the examples and the README; every step unit,
//! `tests/steps/**/*.zed`; and the units the step tests compiled on the day of the census that
//! had a refusal (`programs.txt`, in pieces each under 60 s).
//!
//! The census of 2026-11-12 read all 59,664 distinct units the step tests compiled: each parsed
//! unit was written out by a hook in `ast::unit_all_errors` while the step tests ran, and each
//! was censused as here. The 120 with a refusal are `programs.txt`; the other units hold none, so
//! a refusal that appears in a program a step test writes in its own code, and not in a `.zed`
//! file, shows here only when the census is run again that way (item REFUSAL-census).

mod bench;
mod cases;
mod decided;
mod kinds;
mod programs;
mod seeds;

use std::fmt::Write;
use std::path::Path;

use zedc::front::Diagnostic;
use zedc::run;
use zedc::suppress::Suppress;
use zedc::work::{self, Stage, Work};

/// The refusals of the unit `text`, named `origin`: one line for each diagnostic that is a
/// refusal, `origin`, then `line:col`, whether it rejects the unit or warns, its kinds and its
/// reason, separated by tabs. The reason is the message and, when the phrase of a kind lies in
/// a step or the menu, that step or the menu, every line break written `/`. A refusal that
/// only [`run::load`] reports, after the front accepted the unit, is listed at site `load`.
fn refusals(origin: &str, text: &str, out: &mut String) {
    // One compile gives both results: `run::load` and `Db::front` each checked the unit, twice
    // the work (PERF-guarded-function-walk, `each_unit_is_checked_once`).
    let (front, loaded) = match run::load_front(text.as_bytes()) {
        Ok(both) => both,
        Err(why) => {
            let found = kinds::of(&why);
            if !found.is_empty() {
                line(out, origin, "load", "rejected", &found, &why);
            }
            return;
        }
    };
    let (diagnostics, severity): (&[Diagnostic], &str) = match &front {
        Ok((_, _, warnings)) => (warnings, "warning"),
        Err(ds) => (ds, "rejected"),
    };
    for d in diagnostics {
        let mut all = d.message.clone();
        for s in &d.steps {
            all.push('\n');
            all.push_str(&s.text);
        }
        all.push_str(&d.menu);
        let found = kinds::of(&all);
        if found.is_empty() {
            continue;
        }
        let mut reason = d.message.clone();
        if kinds::of(&d.message).is_empty() {
            let parts = d.steps.iter().map(|s| &*s.text).chain([d.menu.as_str()]);
            for part in parts.filter(|p| !kinds::of(p).is_empty()) {
                reason.push_str(" | ");
                reason.push_str(part);
            }
        }
        line(
            out,
            origin,
            &format!("{}:{}", d.line, d.col),
            severity,
            &found,
            &reason,
        );
    }
    match (&front, &loaded) {
        (Err(ds), Err(why)) => {
            for d in ds {
                assert!(
                    why.contains(&d.message),
                    "{origin}: run::load does not report the rejection `{}`",
                    d.message
                );
            }
        }
        (Err(_), Ok(_)) => panic!("{origin}: run::load loads a unit the front rejects"),
        (Ok(_), Err(why)) => {
            let found = kinds::of(why);
            if !found.is_empty() {
                line(out, origin, "load", "rejected", &found, why);
            }
        }
        (Ok(_), Ok(_)) => {}
    }
}

/// [`refusals`] of `text`, with the checker's scopes lazy, as it makes them, and again with every
/// scope eager (`lazy_check::eager`): the two lists must be the same, each refusal at the same
/// site, by the author's rule of 2026-11-28 that lazy and eager give the same result always
/// (FAIL-main-refused-warning-placement). Every census of a unit uses it: the enabled fences, the
/// step units, the pieces of `programs.txt` and the programs that left the census (`decided`).
/// Red on 46be002ec, whose lazy scopes placed the refused question of
/// `l01_29_repairs_and_printing::refused_warning`'s `star` units at each read where eager ones
/// place it at the test.
fn refusals_both(origin: &str, text: &str, out: &mut String) {
    let mut lazy = String::new();
    refusals(origin, text, &mut lazy);
    let mut eager = String::new();
    zedc::store::product::lazy_check::eager(|| refusals(origin, text, &mut eager));
    assert_eq!(
        lazy, eager,
        "{origin}: lazy (left) and eager (right) scopes differ"
    );
    out.push_str(&lazy);
}

/// Writes one line of the census to `out`.
fn line(out: &mut String, origin: &str, site: &str, severity: &str, kinds: &[&str], why: &str) {
    let why = why.trim().replace('\n', " / ");
    writeln!(
        out,
        "{origin}\t{site}\t{severity}\t{}\t{why}",
        kinds.join(",")
    )
    .expect("a String takes any write");
}

/// The totals of the census `out` by kind, one `kind: count` line each, in the order of
/// [`kinds::KINDS`] then `Other`, with the kinds that have none left out.
fn totals(out: &str) -> String {
    let mut text = String::new();
    let names = kinds::KINDS.iter().map(|k| k.name).chain(["Other"]);
    for name in names {
        let n = out
            .lines()
            .filter(|l| {
                l.split('\t')
                    .nth(3)
                    .is_some_and(|k| k.split(',').any(|k| k == name))
            })
            .count();
        if n > 0 {
            writeln!(text, "{name}: {n}").expect("a String takes any write");
        }
    }
    text
}

/// The census and its totals, as one snapshot text.
fn report(out: &str) -> String {
    format!("{}\n{out}", totals(out))
}

#[cfg(feature = "spec")]
#[test]
fn enabled_fences() {
    let mut out = String::new();
    let fences = zed_tests::fences::all()
        .into_iter()
        .chain(zed_tests::fences::readme());
    let mut n = 0;
    for f in fences.filter(|f| f.layer <= zed_tests::oracle::ENABLED && !f.notation) {
        refusals_both(&f.key, &f.text, &mut out);
        n += 1;
    }
    assert!(n > 0, "the spec and the README have enabled fences");
    insta::assert_snapshot!(report(&out));
}

/// Every `.zed` file under `dir`, in path order.
fn units(dir: &Path, out: &mut Vec<std::path::PathBuf>) {
    let mut entries: Vec<_> = std::fs::read_dir(dir)
        .expect("a directory of the steps")
        .map(|e| e.expect("an entry").path())
        .collect();
    entries.sort();
    for p in entries {
        if p.is_dir() {
            units(&p, out);
        } else if p.extension().is_some_and(|e| e == "zed") {
            out.push(p);
        }
    }
}

#[test]
fn step_units() {
    let root = zed_tests::steps_dir();
    let mut paths = Vec::new();
    units(&root, &mut paths);
    assert!(!paths.is_empty(), "the steps hold `.zed` units");
    let mut out = String::new();
    for p in paths {
        let text = std::fs::read_to_string(&p).expect("a step unit");
        let name = p
            .strip_prefix(&root)
            .expect("under the steps")
            .display()
            .to_string();
        refusals_both(&name, &text, &mut out);
    }
    insta::assert_snapshot!(report(&out));
}

/// PERF-guarded-function-walk: the census checks each unit once, where `run::load` and
/// `Db::front` each checked it, about 38 million instructions a guarded function where one
/// check is 19 (2026-11-28). The checker runs once for a unit accepted with refusals, one it
/// rejects, and one that is not a program's, rejected after the check.
#[test]
fn each_unit_is_checked_once() {
    let units = [
        (bench::guard_functions(2), true),
        ("f(x: int) = x + \"a\";\nmain() {\n}\n".to_string(), false),
        ("f(x: int) = x;\n".to_string(), false),
    ];
    let checks = |f: &dyn Fn()| {
        let ((), report) = work::with(Box::new(Work::default), f);
        let n: u64 = (report.rows.iter())
            .filter(|r| r.stage == Stage::Check)
            .map(|r| r.computed)
            .sum();
        (n, report)
    };
    for (text, accepted) in units {
        assert_eq!(run::load(text.as_bytes()).is_ok(), accepted, "{text}");
        let (n, report) = checks(&|| refusals("unit", &text, &mut String::new()));
        assert_eq!(n, 1, "{text}\n{report}");
        // The negative control: the census as it was, a load and then the front end alone,
        // counts two checks.
        let (n, report) = checks(&|| {
            let _ = run::load(text.as_bytes());
            let _ = zedc::query::Db::new().front(&text);
        });
        assert_eq!(n, 2, "{text}\n{report}");
    }
}

/// The claim behind PERF-guarded-function-walk's step 1, that only the census checked a unit
/// twice: the checker runs once for a unit loaded by `run::load`, by `zedc run`
/// (`run::load_file`, which also stages it) and by `zedc build` (`run::load_file_named`),
/// accepted with refusals or rejected. The negative control, a load and then the front end
/// alone counting two, is in `each_unit_is_checked_once`.
#[test]
fn zedc_run_and_build_check_a_unit_once() {
    let dir = zed_tests::scratch::scratch_dir("m0_12_checked_once");
    let units = [
        ("guarded.zed", bench::guard_functions(2), true),
        (
            "rejected.zed",
            "f(x: int) = x + \"a\";\nmain() {\n}\n".to_string(),
            false,
        ),
    ];
    let checks = |f: &dyn Fn() -> bool| {
        let (ok, report) = work::with(Box::new(Work::default), f);
        let n: u64 = (report.rows.iter())
            .filter(|r| r.stage == Stage::Check)
            .map(|r| r.computed)
            .sum();
        (ok, n, report)
    };
    for (name, text, accepted) in units {
        let path = dir.join(name);
        std::fs::write(&path, &text).expect("the scratch unit is written");
        let file = path.to_str().expect("a scratch path is UTF-8");
        type FileLoad = fn(
            &str,
            &[&str],
            &mut Suppress,
            &mut dyn std::io::Write,
        ) -> Result<run::Program, (u8, String)>;
        let file_load = |load: FileLoad| {
            move || {
                let (mut suppress, _) = Suppress::take(&[]).unwrap();
                load(file, &[], &mut suppress, &mut Vec::new()).is_ok()
            }
        };
        let paths: [(&str, &dyn Fn() -> bool); 3] = [
            ("run::load", &|| run::load(text.as_bytes()).is_ok()),
            ("zedc run", &file_load(run::load_file)),
            ("zedc build", &file_load(run::load_file_named)),
        ];
        for (path, load) in paths {
            let (ok, n, report) = checks(load);
            assert_eq!(ok, accepted, "{path}: {name}");
            assert_eq!(n, 1, "{path}: {name}\n{report}");
        }
    }
}

#[test]
fn kinds_are_found_by_their_phrases() {
    for k in kinds::KINDS {
        assert_eq!(
            kinds::of(&format!("a reason: {}; more", k.phrase)),
            vec![k.name]
        );
    }
    assert_eq!(
        kinds::of("zedc could not decide whether x holds"),
        vec!["Other"]
    );
    assert!(kinds::of("`x` is not defined").is_empty());
}

/// The census of piece `k` of the [`PIECES`] pieces of `programs.txt`.
fn programs_piece(k: usize) -> String {
    census(&programs::piece(k, PIECES))
}

/// The census of `units`.
fn census(units: &[&(String, String)]) -> String {
    assert!(!units.is_empty(), "the piece of the programs holds units");
    let mut out = String::new();
    for (origin, text) in units {
        refusals_both(origin, text, &mut out);
    }
    report(&out)
}

/// The number of pieces of `programs.txt`. Its 120 units took 45 s one after another at load
/// 41, 18 s of it one unit of 165 KB (`l01_26_type_resolution::scaling`, ArrowMeet), and the
/// pieces of 20 units it was split into first took up to 30 s each, run together at load 33.
/// Pieces of 10 units put the large units of `l01_26` and `l01_29` in different pieces.
/// Piece 4 was split once more while its units 47, 48 and 49, from `l01_29_diagnostics` (15,
/// 42 and 78 KB), took 8.4, 3.8 and 8.9 s at load 55; since PERF-refused-site-constant the
/// whole piece takes about 5 s at load 25, and it is one piece again.
/// Since FLAKE-m0_12-seeds-load (2026-11-20) the pieces are dealt ([`programs::every_nth`],
/// whose comment gives the units' times and why), 20 of them: `programs_4`, the units 40 to 49
/// in a run, took 10 to 11 s of CPU and 11 to 18 s alone at load 80, and once ran past its
/// limit of 38 s in a merge check at load 60. In one run of all the pieces of the binary at once,
/// at load 144 to 152 (limits 91 and 95 s), the 20 pieces took 0.2 to 8.3 s each.
const PIECES: usize = 20;

#[test]
fn programs_0() {
    insta::assert_snapshot!(programs_piece(0));
}

#[test]
fn programs_1() {
    insta::assert_snapshot!(programs_piece(1));
}

#[test]
fn programs_2() {
    insta::assert_snapshot!(programs_piece(2));
}

#[test]
fn programs_3() {
    insta::assert_snapshot!(programs_piece(3));
}

#[test]
fn programs_4() {
    insta::assert_snapshot!(programs_piece(4));
}

#[test]
fn programs_5() {
    insta::assert_snapshot!(programs_piece(5));
}

#[test]
fn programs_6() {
    insta::assert_snapshot!(programs_piece(6));
}

#[test]
fn programs_7() {
    insta::assert_snapshot!(programs_piece(7));
}

#[test]
fn programs_8() {
    insta::assert_snapshot!(programs_piece(8));
}

#[test]
fn programs_9() {
    insta::assert_snapshot!(programs_piece(9));
}

#[test]
fn programs_10() {
    insta::assert_snapshot!(programs_piece(10));
}

#[test]
fn programs_11() {
    insta::assert_snapshot!(programs_piece(11));
}

#[test]
fn programs_12() {
    insta::assert_snapshot!(programs_piece(12));
}

#[test]
fn programs_13() {
    insta::assert_snapshot!(programs_piece(13));
}

#[test]
fn programs_14() {
    insta::assert_snapshot!(programs_piece(14));
}

#[test]
fn programs_15() {
    insta::assert_snapshot!(programs_piece(15));
}

#[test]
fn programs_16() {
    insta::assert_snapshot!(programs_piece(16));
}

#[test]
fn programs_17() {
    insta::assert_snapshot!(programs_piece(17));
}

#[test]
fn programs_18() {
    insta::assert_snapshot!(programs_piece(18));
}

#[test]
fn programs_19() {
    insta::assert_snapshot!(programs_piece(19));
}
