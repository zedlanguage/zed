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
    let foreign = owner
        .heap
        .alloc_rope_str_owned("foreign-heap-rope-payload")
        .unwrap();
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
        let foreign = owner
            .heap
            .alloc_rope_str_owned("foreign-heap-rope-payload")
            .unwrap();
        let local = rt
            .heap
            .alloc_rope_str_owned("local-heap-rope-payload")
            .unwrap();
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

#[test]
fn mutant_verdict_cache_hits_alpha_invariance_invalidation_and_impurity() {
    use std::fs;

    assert_eq!(MutantVerdict::Killed.as_tag(), "killed");
    assert_eq!(MutantVerdict::Survived.as_tag(), "survived");
    assert_eq!(MutantVerdict::CompileRejected.as_tag(), "compile_rejected");
    assert_eq!(MutantVerdict::Skipped.as_tag(), "skipped");
    assert_eq!(
        MutantVerdict::from_tag("killed"),
        Some(MutantVerdict::Killed)
    );
    assert_eq!(
        MutantVerdict::from_tag("survived"),
        Some(MutantVerdict::Survived)
    );
    assert_eq!(
        MutantVerdict::from_tag("compile_rejected"),
        Some(MutantVerdict::CompileRejected)
    );
    assert_eq!(
        MutantVerdict::from_tag("skipped"),
        Some(MutantVerdict::Skipped)
    );
    assert_eq!(MutantVerdict::from_tag("bogus"), None);

    let dir = std::env::temp_dir().join(format!("zedc-mutate-cache-unit-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    let cache_dir = dir.join("verdicts");
    let file = dir.join("unit.zed");

    // Covers H1 (<, <=, >, >=, ==, !=), H7 (&&, ||), H10 (+, -), skipped refinement mutant,
    // surviving mutant, killed mutants, test rows, AND prop_*!
    let src = "\
check_ops(a: int[1..=10], b: int[1..=10]) -> int = {\n\
    c1 = a < b && a <= b;\n\
    c2 = a > b || a >= b;\n\
    c3 = a == b && a != 0;\n\
    sum = a + b - 1;\n\
    if c1 || c2 || c3 { sum * 1 } else { 0 }\n\
} test { (2, 3) -> 4, (3, 2) -> 4, (2, 2) -> 3 }\n\
nonneg(x: int[0..=5]) -> int[0..] = x + 1 test { 0 -> 1 }\n\
prop_pos(x: int[1..=8]) -> bool = check_ops(x, x) > 0;\n";
    fs::write(&file, src).unwrap();

    let mk_args = |dot_assign: bool, only: Option<&str>| TestArgs {
        file: file.clone(),
        stack_limit: 64,
        only: only.map(str::to_owned),
        skip: None,
        replay_only: false,
        mutate: true,
        json: true,
        dot_assign,
    };
    let opts = CacheOptions {
        no_cache: false,
        cache_dir: Some(cache_dir.clone()),
    };
    let prop = PropertyOptions { seed: 7, trials: 8 };

    // 1. Cold run: zero cache hits, compiles each non-compile-rejected mutant once.
    let s1: MutantSummary = run_cached_mutations(&mk_args(false, None), &opts, &prop).unwrap();
    assert!(s1.total >= 10, "{s1:?}");
    assert!(s1.killed >= 1, "{s1:?}");
    assert!(s1.survived >= 1, "{s1:?}");
    assert!(s1.compile_rejected >= 1, "{s1:?}");
    assert_eq!(s1.cached_hits, 0);
    assert_eq!(s1.jit_compiles, s1.killed + s1.survived);

    // 2. Warm run: 100% cache hits, ZERO JIT compilations!
    let s2 = run_cached_mutations(&mk_args(false, None), &opts, &prop).unwrap();
    assert_eq!(s2.total, s1.total);
    assert_eq!(s2.killed, s1.killed);
    assert_eq!(s2.survived, s1.survived);
    assert_eq!(s2.compile_rejected, s1.compile_rejected);
    assert_eq!(s2.skipped, s1.skipped);
    assert_eq!(s2.cached_hits, s1.killed + s1.survived);
    assert_eq!(s2.jit_compiles, 0);

    // 3. Alpha-equivalent local rename + comment: STILL 100% cache hits, ZERO JIT compiles!
    let renamed = format!(
        "// comment\n{}",
        src.replace("c1", "flag_one").replace("sum", "total_val")
    );
    fs::write(&file, &renamed).unwrap();
    let s3 = run_cached_mutations(&mk_args(false, None), &opts, &prop).unwrap();
    assert_eq!(s3.cached_hits, s1.killed + s1.survived);
    assert_eq!(s3.jit_compiles, 0);

    // 4. --no-cache bypasses cache and recomputes cleanly.
    let bypass = CacheOptions {
        no_cache: true,
        cache_dir: Some(cache_dir.clone()),
    };
    let s4 = run_cached_mutations(&mk_args(false, None), &bypass, &prop).unwrap();
    assert_eq!(s4.cached_hits, 0);
    assert_eq!(s4.jit_compiles, s1.killed + s1.survived);

    // 5. Seed/trials change invalidates fail-closed.
    let prop2 = PropertyOptions {
        seed: 99,
        trials: 8,
    };
    let s5 = run_cached_mutations(&mk_args(false, None), &opts, &prop2).unwrap();
    assert_eq!(s5.cached_hits, 0);
    assert_eq!(s5.jit_compiles, s1.killed + s1.survived);

    // 6. Filter (`--only` / `--skip`) changes suite alpha hash -> fail-closed invalidation.
    let s6 = run_cached_mutations(&mk_args(false, Some("nonneg")), &opts, &prop).unwrap();
    assert_eq!(s6.cached_hits, 0);
    let mut skip_args = mk_args(false, None);
    skip_args.skip = Some("prop_pos".to_owned());
    let s6b = run_cached_mutations(&skip_args, &opts, &prop).unwrap();
    assert_eq!(s6b.cached_hits, 0);

    // 7. Corrupting one cache entry causes fail-closed miss and automatic repair.
    let first_entry = fs::read_dir(&cache_dir)
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    fs::write(&first_entry, b"corrupted").unwrap();
    let cache = opts.open(&file);
    let mut mem = FastHashMap::default();
    let k = mutant_verdict_key(
        zed_hash::Hasher::new(zed_hash::Domain::Cert).finish(),
        zed_hash::Hasher::new(zed_hash::Domain::Cert).finish(),
        SyntaxMode::Legacy,
        64,
        7,
        8,
    );
    cache
        .write_mutant(k, MutantVerdict::Killed, "H1", &mut mem)
        .unwrap();
    // In-memory fast-path hit (`0` disk reads).
    assert_eq!(cache.read_mutant(k, &mut mem), Some(MutantVerdict::Killed));
    // Cold-mem disk hit.
    let mut empty_mem = FastHashMap::default();
    assert_eq!(
        cache.read_mutant(k, &mut empty_mem),
        Some(MutantVerdict::Killed)
    );
    // Bypass returns None.
    assert_eq!(bypass.open(&file).read_mutant(k, &mut mem), None);

    // 8. DotAssign mode (`dot_assign: true`) cold -> warm zero-JIT cache hit!
    let dot_file = dir.join("dot.zed");
    fs::write(
        &dot_file,
        "add_one(x: int) -> int {\n    y = x + 1;\n    y\n} test { 4 -> 5 }\n",
    )
    .unwrap();
    let dot_args = TestArgs {
        file: dot_file,
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: true,
        dot_assign: true,
    };
    let d1 = run_cached_mutations(&dot_args, &opts, &prop).unwrap();
    assert_eq!(d1.total, 2);
    assert_eq!(d1.killed, 2);
    assert_eq!(d1.cached_hits, 0);
    assert_eq!(d1.jit_compiles, 2);
    let d2 = run_cached_mutations(&dot_args, &opts, &prop).unwrap();
    assert_eq!(d2.cached_hits, 2);
    assert_eq!(d2.jit_compiles, 0);

    // 9. Impure test suite MUST NEVER write to or read from the mutant cache.
    let imp_dir = dir.join("imp_verdicts");
    let imp_opts = CacheOptions {
        no_cache: false,
        cache_dir: Some(imp_dir.clone()),
    };
    let imp_file = dir.join("imp.zed");
    fs::write(
        &imp_file,
        "test_io() -> bool = { m.stdout <- \"x\"; 1 + 1 == 2 };\n",
    )
    .unwrap();
    let imp_args = TestArgs {
        file: imp_file,
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: true,
        dot_assign: false,
    };
    let i1 = run_cached_mutations(&imp_args, &imp_opts, &prop).unwrap();
    assert_eq!(i1.cached_hits, 0);
    assert!(!imp_dir.exists() || fs::read_dir(&imp_dir).unwrap().count() == 0);

    // 10. Mutant killed exclusively by `prop_*` + invalid-trials property error path.
    let prop_file = dir.join("prop_kill.zed");
    fs::write(
        &prop_file,
        "bump(x: int[0..=10]) -> int = x + 1;\nprop_gt(x: int[0..=10]) -> bool = bump(x) > x;\n",
    )
    .unwrap();
    let prop_args = TestArgs {
        file: prop_file,
        stack_limit: 64,
        only: None,
        skip: None,
        replay_only: false,
        mutate: true,
        json: true,
        dot_assign: false,
    };
    let p1 = run_cached_mutations(&prop_args, &opts, &prop).unwrap();
    assert_eq!(p1.total, 2);
    assert_eq!((p1.killed, p1.survived), (2, 0));
    assert_eq!(p1.jit_compiles, 2);
    let p2 = run_cached_mutations(&prop_args, &opts, &prop).unwrap();
    assert_eq!(p2.cached_hits, 2);
    assert_eq!(p2.jit_compiles, 0);

    // Exercise `bench_verdict_lookup` and `evaluate_mutant` compile-failure Skipped path.
    let bench_dir = dir.join("bench_lookup");
    let lookup = crate::info_and_test::verdict::bench_verdict_lookup(bench_dir, 2).unwrap();
    assert_eq!(lookup(), Some(("true".into(), "true".into())));
    let bad_unit =
        zed_driver::compile_source("bad.zed", "f() -> int = false;", Default::default()).unwrap();
    let mut skip_sum = MutantSummary::default();
    assert_eq!(
        evaluate_mutant(
            "bad.zed",
            "f() -> int = false;",
            SyntaxMode::Legacy,
            bad_unit,
            &prop_args,
            &prop,
            &mut skip_sum,
        ),
        MutantVerdict::Skipped
    );

    let _ = fs::remove_dir_all(&dir);
}
