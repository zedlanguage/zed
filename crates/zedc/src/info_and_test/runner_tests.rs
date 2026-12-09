//! Native ownership and failed cache-miss regression cases.
#![forbid(unsafe_code)]
use super::*;

#[test]
fn compare_releases_heap_results_on_missing_native_target() {
    let unit = native::check(
        "test",
        "words() = [\"one\", \"two\"];",
        zed_driver::SyntaxMode::Legacy,
    )
    .unwrap();
    let jit = native::compile(&unit).unwrap();
    let name = unit.interner.get("words").unwrap();
    let rt = RtContext::new(64);
    let mut owner = RtContext::new(64);
    let foreign = owner.heap.alloc_rope_str_owned("foreign").unwrap();
    let number = zed_rt::OwnedWord::int(1);
    assert!(compare_values(&rt, &unit, &foreign, &number, "bad actual").is_err());
    assert!(compare_values(&rt, &unit, &number, &foreign, "bad expected").is_err());
    owner.heap.release(foreign).unwrap();
    let rejected =
        zed_driver::compile_source("invalid", "f() -> int = false;", Default::default()).unwrap();
    let cache = CacheOptions::default().open(std::path::Path::new("."));
    let mut hits = 0;
    let mut compiled_jit = None;
    let call_words = |jit: &JitModule| compare(jit, &unit, [name, name], "words", 64);
    assert!(
        cached(
            &cache,
            None,
            "words",
            &mut hits,
            &mut compiled_jit,
            &rejected,
            call_words
        )
        .is_err()
    );
    assert!(compiled_jit.is_none());
    assert!(
        cached(
            &cache,
            None,
            "words",
            &mut hits,
            &mut compiled_jit,
            &unit,
            call_words
        )
        .unwrap()
        .passed
    );
    assert_eq!(hits, 0);
    let missing = SymId(u32::MAX);
    for names in [[name, missing], [missing, name]] {
        assert!(compare(&jit, &unit, names, "words", 64).is_err());
    }
    assert!(
        compare(&jit, &unit, [name, name], "words", 64)
            .unwrap()
            .passed
    );
}

#[test]
fn properties_reject_missing_signature_or_native_entry() {
    let unit = native::check(
        "p.zed",
        "prop_a(x: int) = x == x;",
        zed_driver::SyntaxMode::Legacy,
    )
    .unwrap();
    let jit = native::compile(&unit).unwrap();
    let (name, def, _) = unit.elaborated().unwrap().kernel.functions[0];
    let opts = PropertyOptions { seed: 5, trials: 1 };
    let err =
        property::run(&unit, &jit, name, zed_resolve::DefId(u32::MAX), &opts, 64).unwrap_err();
    assert!(err.to_string().contains("callable"));
    assert!(property::run(&unit, &jit, SymId(u32::MAX), def, &opts, 64).is_err());
}

#[test]
fn a_foreign_word_does_not_prevent_releasing_its_companion() {
    let mut owner = RtContext::new(64);
    let mut rt = RtContext::new(64);
    for swap in [false, true] {
        let foreign = owner.heap.alloc_rope_str_owned("foreign").unwrap();
        let local = rt.heap.alloc_rope_str_owned("local").unwrap();
        let mut pair = [foreign, local];
        if swap {
            pair.swap(0, 1);
        }
        let failure = release_pair(&mut rt, pair).unwrap_err();
        owner.heap.release(failure.owned).unwrap();
        native::check_heap(&rt).unwrap();
        native::check_heap(&owner).unwrap();
    }
}
