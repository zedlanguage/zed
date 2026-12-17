//! End-to-end tests and Core-0 Hardware-PMU scaling proofs for First-Class Bijective Maps
//! (`K <-> V` with `.inv`): surface syntax, `CanonFmt` idempotency, `zed-types` semantics,
//! `zed-check` duplicate-key/duplicate-value diagnostics, total forward/inverse indexing,
//! and `1x -> 8x` linear/O(1) scaling with fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::bimap::{E_DUP_BIMAP_KEY, E_DUP_BIMAP_VAL};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_diag::Severity;
use zed_domains::Interval;
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::{Decl, DisplayExpr, Expr, Type as AstType};
use zed_syntax::{
    SyntaxError, check_modules_structurally_equal, format_module, format_source_canonical, lex,
    parse_module, token::TokenKind,
};
use zed_types::{
    LookupOutcome, MissAtomKind, TypeArena, TypeNode, classify_lookup, format_type, is_empty,
    is_subtype,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn check_src(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "unexpected parse errors: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| d.code.to_string())
        .collect()
}

#[test]
fn syntax_lex_parse_and_canon_fmt_roundtrip() {
    let mut interner = Interner::new();
    let tokens = lex(FileId(0), "<-> <- ->", &mut interner).expect("lex tokens");
    let kinds: Vec<TokenKind> = tokens.iter().map(|t| t.kind).collect();
    assert_eq!(
        kinds,
        vec![
            TokenKind::BiArrow,
            TokenKind::LeftArrow,
            TokenKind::Arrow,
            TokenKind::Eof,
        ]
    );

    let src = "type Opcode = (#add | #sub | #mul) <-> (0 | 1 | 2);\n\
               make_ops() -> Opcode = { #add <-> 0, #sub <-> 1, #mul <-> 2 };\n";
    let parsed1 = parse_module(FileId(0), src, &mut interner);
    assert!(parsed1.errors.is_empty(), "{:?}", parsed1.errors);
    assert_eq!(parsed1.top_decls.len(), 2);

    assert!(matches!(
        parsed1.arena.decl(parsed1.top_decls[0]),
        Some(Decl::TypeAlias { ty, .. }) if matches!(parsed1.arena.ty(*ty), Some(AstType::BiMap { .. }))
    ));
    assert!(matches!(
        parsed1.arena.decl(parsed1.top_decls[1]),
        Some(Decl::Function { body, .. })
            if matches!(parsed1.arena.expr(*body), Some(Expr::Display(DisplayExpr::BiMap(entries))) if entries.len() == 3)
    ));

    // Verify CanonFmt idempotency and structural AST equality.
    let fmt1 = format_source_canonical(FileId(0), src).expect("canonical format 1");
    let fmt2 = format_source_canonical(FileId(0), &fmt1.formatted).expect("canonical format 2");
    assert_eq!(
        fmt1.formatted, fmt2.formatted,
        "CanonFmt must be strictly idempotent"
    );
    let mut interner2 = Interner::new();
    let parsed2 = parse_module(FileId(0), &fmt1.formatted, &mut interner2);
    assert!(parsed2.errors.is_empty(), "{:?}", parsed2.errors);
    assert!(
        check_modules_structurally_equal(
            &parsed1.arena,
            &interner,
            &parsed1.top_decls,
            &parsed2.arena,
            &interner2,
            &parsed2.top_decls,
        )
        .is_ok(),
        "CanonFmt must preserve AST structure"
    );
}

#[test]
fn syntax_rejects_mixed_bimap_display_and_compound_lhs() {
    let mut interner = Interner::new();
    let mixed_map = parse_module(
        FileId(0),
        "f() = { #add <-> 0, #sub -> 1 };\n",
        &mut interner,
    );
    assert!(
        mixed_map
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::MixedDisplayEntries { .. })),
        "expected MixedDisplayEntries for mixed <-> and ->, got {:?}",
        mixed_map.errors
    );

    let mixed_set = parse_module(FileId(0), "f() = { #add <-> 0, #sub };\n", &mut interner);
    assert!(
        mixed_set
            .errors
            .iter()
            .any(|e| matches!(e, SyntaxError::MixedDisplayEntries { .. })),
        "expected MixedDisplayEntries for mixed <-> and set elem, got {:?}",
        mixed_set.errors
    );

    let compound_lhs = parse_module(FileId(0), "type Bad = int | str <-> int;\n", &mut interner);
    assert!(
        !compound_lhs.errors.is_empty(),
        "compound LHS before <-> must require parentheses"
    );
}

#[test]
fn types_bimap_involution_subtyping_emptiness_and_lookup() {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let a_add = arena.atom(interner.intern("add"));
    let a_sub = arena.atom(interner.intern("sub"));
    let a_mul = arena.atom(interner.intern("mul"));
    let i0 = arena.int_interval(Interval::from_i64(0, 0));
    let i1 = arena.int_interval(Interval::from_i64(1, 1));
    let i2 = arena.int_interval(Interval::from_i64(2, 2));

    let keys = arena.union([a_add, a_sub]);
    let vals = arena.union([i0, i1]);
    let bm_total = arena.bimap(keys, vals, true);
    let bm_partial = arena.bimap(keys, vals, false);
    let wide_k = arena.union([a_add, a_sub, a_mul]);
    let wide_v = arena.union([i0, i1, i2]);
    let bm_wide = arena.bimap(wide_k, wide_v, false);

    // Exact O(1) involution: inv(inv(m)) == m.
    let inv = arena.bimap_inv(bm_total).expect("bimap_inv on BiMap");
    assert_eq!(arena.bimap_inv(inv), Some(bm_total));
    assert_eq!(arena.bimap_inv(arena.int_ty), None);

    // Printing: K <-> V when total, K <->? V when partial.
    assert!(format_type(&arena, &interner, bm_total).contains("<->"));
    assert!(format_type(&arena, &interner, bm_partial).contains("<->?"));

    // Subtyping: total <: partial, NOT partial <: total.
    assert!(is_subtype(&arena, bm_total, bm_partial).unwrap());
    assert!(!is_subtype(&arena, bm_partial, bm_total).unwrap());
    // Partial covariance; total exact-domain invariance.
    assert!(is_subtype(&arena, bm_partial, bm_wide).unwrap());
    let bm_wide_total = arena.bimap(wide_k, wide_v, true);
    assert!(!is_subtype(&arena, bm_total, bm_wide_total).unwrap());
    assert!(!is_subtype(&arena, bm_wide_total, bm_total).unwrap());

    // BiMap <: Morphism, NOT Morphism <: BiMap.
    let morph = arena.morphism(keys, vals, false);
    assert!(is_subtype(&arena, bm_total, morph).unwrap());
    assert!(!is_subtype(&arena, morph, bm_total).unwrap());
    assert!(!is_subtype(&arena, morph, bm_partial).unwrap());

    // Emptiness: total bijection with empty K and non-empty V (or vice versa) is uninhabited.
    let empty_kv = arena.bimap(arena.never, arena.int_ty, true);
    let empty_vk = arena.bimap(arena.int_ty, arena.never, true);
    let empty_both = arena.bimap(arena.never, arena.never, true);
    let partial_empty_k = arena.bimap(arena.never, arena.int_ty, false);
    assert!(is_empty(&arena, empty_kv).unwrap());
    assert!(is_empty(&arena, empty_vk).unwrap());
    assert!(!is_empty(&arena, empty_both).unwrap());
    assert!(!is_empty(&arena, partial_empty_k).unwrap());
    assert!(!is_empty(&arena, bm_total).unwrap());

    // Forward & inverse classify_lookup.
    assert_eq!(
        classify_lookup(&mut arena, bm_total, a_add),
        LookupOutcome::Total(vals)
    );
    assert_eq!(
        classify_lookup(&mut arena, inv, i0),
        LookupOutcome::Total(keys)
    );
    assert_eq!(
        classify_lookup(&mut arena, bm_total, a_mul),
        LookupOutcome::AlwaysMiss
    );
    let wide_key = arena.union([a_add, a_mul]);
    assert_eq!(
        classify_lookup(&mut arena, bm_total, wide_key),
        LookupOutcome::Fallible {
            val: vals,
            miss: MissAtomKind::NotFound,
        }
    );
    assert_eq!(
        classify_lookup(&mut arena, bm_partial, a_add),
        LookupOutcome::Fallible {
            val: vals,
            miss: MissAtomKind::NotFound,
        }
    );

    // Recursive Mu containing BiMap exercises mu_subst/mu_check/mu_analysis.
    let mu_var = arena.mu_var(0);
    let bm_rec = arena.bimap(arena.int_ty, mu_var, false);
    let mu_ty = arena.mu(None, bm_rec).expect("well-formed mu bimap");
    assert!(matches!(arena.get(mu_ty), Some(TypeNode::Mu { .. })));
}

#[test]
fn check_bimap_total_forward_inverse_and_fields() {
    let src = "\
ops() -> (#add | #sub | #mul) <-> (0 | 1 | 2) = { #add <-> 0, #sub <-> 1, #mul <-> 2 };\n\
encode(op: #add | #sub | #mul) -> 0 | 1 | 2 = { m = ops(); m[op] };\n\
decode(code: 0 | 1 | 2) -> #add | #sub | #mul = { m = ops(); m.inv[code] };\n\
roundtrip(op: #add | #sub | #mul) -> 0 | 1 | 2 = { m = ops(); m.inv.inv[op] };\n\
inspect_fields() -> (int, int, [#add | #sub | #mul], [0 | 1 | 2], bool, bool) = {\n\
  m = ops(); (m.len, len(m), m.keys, m.values, #add in m, 0 in m.inv)\n};\n";
    let errs = check_src(src);
    assert!(errs.is_empty(), "expected zero errors, got {errs:?}");
}

#[test]
fn check_bimap_rejects_dup_keys_dup_vals_and_unhandled_misses() {
    for src in [
        "f() = { #add <-> 0, #add <-> 1 };\n",
        "f() = { 1 <-> #a, 1 <-> #b };\n",
        "f() = { \"x\" <-> 1, \"x\" <-> 2 };\n",
        "f() = { true <-> 1, true <-> 2 };\n",
    ] {
        let errs = check_src(src);
        assert!(
            errs.iter().any(|c| c == E_DUP_BIMAP_KEY),
            "expected {E_DUP_BIMAP_KEY} for `{src}`, got {errs:?}"
        );
    }

    for src in [
        "f() = { #add <-> 0, #sub <-> 0 };\n",
        "f() = { 1 <-> #same, 2 <-> #same };\n",
        "f() = { 1 <-> \"dup\", 2 <-> \"dup\" };\n",
        "f() = { 1 <-> false, 2 <-> false };\n",
    ] {
        let errs = check_src(src);
        assert!(
            errs.iter().any(|c| c == E_DUP_BIMAP_VAL),
            "expected {E_DUP_BIMAP_VAL} for `{src}`, got {errs:?}"
        );
    }

    let unhandled_fwd = "f(k: #add | #div) -> int = { m = { #add <-> 0, #sub <-> 1 }; m[k] };\n";
    let errs = check_src(unhandled_fwd);
    assert!(
        errs.iter().any(|c| c == "E_UNHANDLED_FAILURE"),
        "expected E_UNHANDLED_FAILURE on wider forward lookup, got {errs:?}"
    );

    let unhandled_inv =
        "f(v: 0 | 9) -> #add | #sub = { m = { #add <-> 0, #sub <-> 1 }; m.inv[v] };\n";
    let errs_inv = check_src(unhandled_inv);
    assert!(
        errs_inv.iter().any(|c| c == "E_UNHANDLED_FAILURE"),
        "expected E_UNHANDLED_FAILURE on wider inverse lookup, got {errs_inv:?}"
    );

    let bad_val = "f(x: f64) = { 1 <-> x };\n";
    let errs_val = check_src(bad_val);
    assert!(
        errs_val.iter().any(|c| c == "E_INVALID_KEY_TYPE"),
        "expected E_INVALID_KEY_TYPE on non-keyable bimap value, got {errs_val:?}"
    );

    // Parenthesized and tuple literal keys/values + duplicate tuple key + unknown field.
    let paren_tup = "g() -> ((1, 2) | (3, 4)) <-> (#a | #b) = { ((1, 2)) <-> (#a), (3, 4) <-> #b };\nh() -> int = { m = g(); m.count };\n";
    assert!(check_src(paren_tup).is_empty());

    let dup_tup = "f() = { (1, 2) <-> #a, (1, 2) <-> #b };
";
    assert!(check_src(dup_tup).iter().any(|c| c == E_DUP_BIMAP_KEY));

    let dyn_tup = "f(x: int) = { (1, x) <-> 0, (2, x) <-> 1 };\n";
    assert!(check_src(dyn_tup).is_empty());
    let bad_field = "f() = { m = { #a <-> 0 }; m.bogus };
";
    assert!(!check_src(bad_field).is_empty());
}

fn gen_bimap_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 32 + 128);
    src.push_str("make_bi() = {\n");
    for i in 0..n {
        let _ = writeln!(src, "    {i} <-> \"v{i}\",");
    }
    src.push_str("};\n");
    src
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok()
    );
    assert!(rep.assert_bytes(BytesExpectation::MustAllocate).is_ok());
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= PREFERRED_RATIO);
    }
}

#[test]
fn pmu_bimap_lex_parse_fmt_check_scales_linearly_64_to_512() -> TestRes {
    let rep = check_scaling_fresh(
        "r10_bimap_end_to_end_256_to_2048",
        256,
        3,
        gen_bimap_source,
        |src| {
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty());
            let formatted = format_module(&parsed.arena, &interner, &parsed.top_decls);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            black_box((formatted.len(), typed.diags.len()));
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_bimap_inv_is_o1_zero_alloc() -> TestRes {
    let rep = check_scaling_fresh(
        "r10_bimap_inv_o1_zero_alloc",
        64,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let ks: Vec<_> = (0..n)
                .map(|i| arena.int_interval(Interval::from_i64(i as i64, i as i64)))
                .collect();
            let vs: Vec<_> = (0..n)
                .map(|i| {
                    let v = (i + 10_000) as i64;
                    arena.int_interval(Interval::from_i64(v, v))
                })
                .collect();
            let k = arena.union(ks);
            let v = arena.union(vs);
            let bm = arena.bimap(k, v, true);
            let inv = arena.bimap_inv(bm).expect("inv");
            (arena, bm, inv)
        },
        |(mut arena, bm, inv)| {
            let mut cur = bm;
            for _ in 0..1000 {
                cur = arena.bimap_inv(cur).expect("inv");
            }
            assert_eq!(cur, bm);
            black_box((cur, inv));
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.work_ratio <= 2.0,
        "O(1) bimap_inv work ratio {:.2}x > 2.0x",
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "cached bimap_inv must allocate 0 bytes"
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() {
    let quad = check_scaling_fresh(
        "r10_bimap_neg_quadratic",
        64,
        3,
        |n| {
            (0..n)
                .map(|i| (i as u64, (i + 10_000) as u64))
                .collect::<Vec<_>>()
        },
        |pairs| {
            let mut dups = 0usize;
            for i in 0..pairs.len() {
                for j in (i + 1)..pairs.len() {
                    if pairs[i].0 == pairs[j].0 || pairs[i].1 == pairs[j].1 {
                        dups += 1;
                    }
                }
            }
            black_box(dups);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for quadratic control, got {quad:?}"
    );

    let rep = check_scaling_fresh(
        "r10_bimap_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )
    .expect("linear alloc succeeds");
    assert!(
        matches!(
            rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation when asserting ExpectZero on allocating closure"
    );
}
