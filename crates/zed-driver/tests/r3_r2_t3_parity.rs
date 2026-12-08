//! 4-way differential parity suite (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped standalone AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`)
//! covering:
//! 1. Wildcard `_ = x;` / `x;` / `a, _ = (1, x);` failure-atom propagation on
//!    `Any` and `!int` (Invariant 18),
//! 2. `Seq(#a, #b).rangeSummary(0, 2)` canonical `#errs(Set(#a, #b))` and
//!    all-atom `PamSeq` empty `rangeSummary(0, 0)` across `int`/`f64`/`rat`,
//! 3. `Map.sortBy` / `sortByDesc` / `chunkBy` passing actual `(k, v)` pairs,
//! 4. `sliceByKey` 4-way parity across fallible `key_fn`, `PVec`, `Range`,
//!    `Map.sliceByKey((k, _v) -> k, ...)`, and `Set`,
//! 5. `#boundary` `V | K` widening with heap-allocated `Utf8String` and `[int]`
//!    keys (`live_objects() == 0`),
//! 6. `discardTopDown` 2-arg tuple keypaths (`K_0 | (K_0, K_1) | (K_0, K_1, K_2)`),
//!    nested `[T]` preservation, and depth-3 `Range`/`Set` conversion,
//! 7. Homogeneous collection union `.len` / `len(...)` and `Any` return wire-tag
//!    canonical normalization in `verify_differential`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::OptLevel;
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, compile_source,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);
    Ok(rep)
}

#[test]
fn wildcard_any_and_neg_type_failure_atoms_4way_parity() -> TestRes {
    // 1. Rejects unhandled `Any` and `!int` wildcard discards in `-> int`.
    for bad_src in [
        "produce(f: bool) -> Any = if f { #boom } else { \"ok\" };\nmain() -> int = { local x: Any = produce(true); _ = x; 0 };\n",
        "produce(f: bool) -> !int = if f { #boom } else { \"ok\" };\nmain() -> int = { local x: !int = produce(true); _ = x; 0 };\n",
        "produce(f: bool) -> Any = if f { #boom } else { 7 };\nmain() -> int = { local a, _ = (1, produce(true)); a };\n",
    ] {
        let unit = compile_source("bad_wild.zed", bad_src, CompileConfig::default())?;
        assert!(
            unit.has_errors(),
            "expected unhandled failure error for:\n{bad_src}"
        );
    }

    // 2. Propagates `#boom` cleanly across all 4 tiers for `_ = x;`, `x;`, and `a, _ = (1, x);`
    //    on both `Any` and `!int` (and returns normal result when `x` is non-atom).
    let wild_any_src = r#"
mk_any(fail: bool) -> Any = if fail { #boom } else { "hello" };
mk_neg(fail: bool) -> !int = if fail { #zap } else { "world" };

run_wild(f1: bool, f2: bool, f3: bool) -> int | #_ = {
    local x: Any = mk_any(f1);
    _ = x;
    local y: !int = mk_neg(f2);
    _ = y;
    local a, _ = (40, mk_any(f3));
    a + 2
};

main() -> (int | #_, int | #_, int | #_, int | #_, int) = (
    run_wild(false, false, false),
    run_wild(true, false, false),
    run_wild(false, true, false),
    run_wild(false, false, true),
    run_wild(true, false, false) else #boom -> 91 else _ -> 92,
);
"#;
    let rep = verify_differential("wild_any_neg_4way", wild_any_src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.aot_canonical.starts_with("tuple:(int:42,atom:"));
    assert!(rep.aot_canonical.ends_with(",int:91)"));
    Ok(())
}

#[test]
fn range_summary_errs_and_empty_all_atom_identities_4way_parity() -> TestRes {
    // 1. `Seq(#a, #b).rangeSummary(0, 2)` produces canonical `#errs(Set(#a, #b))` 4-way!
    let errs_src = r#"
main() -> int | #a | #b | #errs(Any) = Seq(10, #a, #b, 20).rangeSummary(1, 3);
"#;
    let rep = verify_differential(
        "range_summary_errs_4way",
        errs_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_canonical.contains("(set:{atom:"),
        "expected canonical #errs(set:{{...}}), got {}",
        rep.aot_canonical
    );

    // 2. Empty `rangeSummary(0, 0)` on all-atom `PamSeq` for `f64` (`-0.0`), `int` (`0`), `rat` (`0/1`).
    let empty_id_src = r#"
sum_f64() -> f64 | #na = {
    local xs: [f64 | #na] = Seq(#na, #na, #na);
    xs.rangeSummary(0, 0)
};
sum_int() -> int | #na = {
    local xs: [int | #na] = Seq(#na, #na);
    xs.rangeSummary(0, 0)
};
sum_rat() -> rat | #na = {
    local xs: [rat | #na] = Seq(#na, #na);
    xs.rangeSummary(0, 0)
};
sum_pure_atoms() -> Any = Seq(#na, #nb).rangeSummary(0, 0);

main() -> (f64 | #na, int | #na, rat | #na, Any) = (
    sum_f64(),
    sum_int(),
    sum_rat(),
    sum_pure_atoms(),
);
"#;
    assert_4way(
        "empty_pam_seq_identities_4way",
        empty_id_src,
        "tuple:(f64:0x8000000000000000,int:0,rat:0/1,int:0)",
    )?;
    Ok(())
}

#[test]
fn map_sort_by_chunk_by_and_slice_by_key_4way_parity() -> TestRes {
    // 1. `Map.sortBy`, `Map.sortByDesc`, and `Map.chunkBy` pass actual map keys `k` (100, 200, 300).
    let map_kv_src = r#"
sort_key(k: int, v: int) -> int = k + v * 10;
main() -> ([int], [int], [[int]]) = {
    local m = Map((100, 3), (200, 1), (300, 2));
    local up_seq = m.sortBy(sort_key);
    local down_seq = m.sortByDesc(sort_key);
    local chunks = m.chunkBy((k, _v) -> if k < 250 { 0 } else { 1 });
    (up_seq, down_seq, chunks)
};
"#;
    assert_4way(
        "map_sort_chunk_by_actual_keys_4way",
        map_kv_src,
        "tuple:(array:[int:3,int:1,int:2],array:[int:2,int:1,int:3],array:[array:[int:3,int:1],array:[int:2]])",
    )?;

    // 2. `sliceByKey` across fallible `key_fn` (linear scan 4-way parity!), `PVec`, `Range`,
    //    `Map.sliceByKey((k, _v) -> k, ...)`, `Set`, and bare `Map.sliceByKey`.
    let slice_src = r#"
kf(x: int) -> int | #divByZero = 100 div x;

fallible_seq(z: bool) -> ([int] | #divByZero, [int] | #divByZero) = {
    local xs = Seq(10, 5, 2).sortBy(kf) else #divByZero -> [];
    local ok_part = xs.sliceByKey(kf, 15..=60);
    local one_elem = if z { [0] } else { [2] };
    local fail_part = one_elem.sliceByKey(x -> 100 div x, 10..=60);
    (ok_part, fail_part)
};

pvec_and_range() -> ([int], [int], [int]) = {
    local pv = [10, 20, 30, 40, 50].sliceByKey(20..=40);
    local r1 = (10..=50).sliceByKey(22..<25);
    local r2 = (10..=50).sliceByKey(x -> x, 30..=33);
    (pv, r1, r2)
};

map_and_set_slices() -> (Map(Utf8String, int), Set(int), Map(int, int)) = {
    local m = Map(("a", 1), ("b", 2), ("c", 3), ("d", 4));
    local m_id = m.sliceByKey((k, _v) -> k, "b", "c");
    local s = Set(10, 20, 30, 40).sliceByKey(x -> x, 15..=35);
    local m_bare = Map((1, 10), (2, 20), (3, 30), (4, 40)).sliceByKey(2..=3);
    (m_id, s, m_bare)
};

main() -> (([int] | #divByZero, [int] | #divByZero), ([int], [int], [int]), (Map(Utf8String, int), Set(int), Map(int, int))) = (
    fallible_seq(true),
    pvec_and_range(),
    map_and_set_slices(),
);
"#;
    let rep = verify_differential(
        "slice_by_key_full_4way",
        slice_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_canonical
            .contains("tuple:(array:[int:5,int:2],atom:0)"),
        "unexpected fallible sliceByKey output: {}",
        rep.aot_canonical
    );
    assert!(
        rep.aot_canonical.contains(
            "array:[int:20,int:30,int:40],array:[int:22,int:23,int:24],array:[int:30,int:31,int:32,int:33]"
        ),
        "unexpected sliceByKey output: {}",
        rep.aot_canonical
    );
    assert!(
        rep.aot_canonical.contains(
            "map:{str:\"b\"=>int:2,str:\"c\"=>int:3},set:{int:20,int:30},map:{int:2=>int:20,int:3=>int:30}"
        ),
        "unexpected map/set sliceByKey output: {}",
        rep.aot_canonical
    );
    Ok(())
}

#[test]
fn boundary_heap_keys_and_discard_top_down_depth3_4way_parity() -> TestRes {
    // 1. `#boundary` with heap-allocated `Utf8String` and `[int]` keys (`K </: V`) across
    //    `Map.where`, `[T].filter`, `Set.filter`, and multi-level `discardTopDown` (`live_objects == 0`!).
    let boundary_heap_src = r#"
main() -> (int | Utf8String, [int] | int, [Utf8String | int], Utf8String | Map(int, int | Utf8String)) = {
    local k_str = "heap_" ++ "key_alpha";
    local m_str = Map((k_str, 99), ("drop_me", -1)).where(v -> if v > 0 { #boundary } else { false });
    local v_str = m_str["heap_key_alpha"] else #notFound -> 0;

    local k_arr = [10, 20, 30];
    local m_arr = Map((k_arr, 7)).where(_v -> #boundary);
    local v_arr = m_arr[[10, 20, 30]] else #notFound -> 0;

    local arr_filt = ["keep_str", "turn_idx"].filter(s -> if s == "keep_str" { true } else { #boundary });

    local nested: Map(Utf8String, Map(int, Utf8String)) = Map(
        ("outer_hit", Map((1, "x"))),
        ("outer_desc", Map((77, "leaf_boundary"), (88, "leaf_keep"))),
    );
    local td = discardTopDown(nested, (k, _v) ->
        if k == "outer_hit" || k == ("outer_desc", 77) {
            #boundary
        } else {
            true
        }
    );
    local td_hit = td["outer_hit"] else #notFound -> "missing";

    (v_str, v_arr, arr_filt, td_hit)
};
"#;
    let fast_cfg = OracleConfig {
        opt_level: OptLevel::Fast,
        ..OracleConfig::default()
    };
    for cfg in [OracleConfig::default(), fast_cfg] {
        let rep = verify_differential("boundary_heap_keys_4way", boundary_heap_src, &cfg)?;
        let exp = "tuple:(str:\"heap_key_alpha\",array:[int:10,int:20,int:30],array:[str:\"keep_str\",int:1],str:\"outer_hit\")";
        assert_eq!(rep.kernel_canonical, exp);
        assert_eq!(rep.jit_pre_pe_canonical, exp);
        assert_eq!(rep.jit_post_pe_canonical, exp);
        assert_eq!(rep.aot_canonical, exp);
    }

    // 2. `discardTopDown` 2-arg tuple keypaths (depth 2 & depth 3), nested `[T]` preservation,
    //    and depth-3 `Range(int)` / `Set(int)` conversion 4-way!
    let td_depth3_src = r#"
main() -> (int, [int | #err], int) = {
    local allow1 = Map((1, 1));
    local allow2 = Map(((1, 10), 1));
    local nested2: Map(int, Map(int, int)) = Map((1, Map((10, 5), (20, 6))));
    local out2 = discardTopDown(nested2, (k, _v) -> (k in allow1) || (k in allow2));
    local inner2 = out2[1] else #notFound -> Map();

    local with_arr: Map(int, [int | #err]) = Map((1, [10, #err]), (2, []));
    local out_arr = discardTopDown(with_arr, (k, _v) -> k == 1);
    local kept_arr = out_arr[1] else #notFound -> [];

    local d3_rng: Map(int, Map(int, Range(int))) = Map((1, Map((2, 10..=12))));
    local out_d3 = discardTopDown(d3_rng, (k, _v) -> k != (1, 2, 11));
    local m_l1 = out_d3[1] else #notFound -> Map();
    local m_l2 = m_l1[2] else #notFound -> Map();
    local v10 = m_l2[10] else #notFound -> 0;
    local v11 = m_l2[11] else #notFound -> 0;
    local v12 = m_l2[12] else #notFound -> 0;

    (inner2.len, kept_arr, v10 * 100 + v11 * 10 + v12)
};
"#;
    let rep_td = verify_differential(
        "discard_top_down_depth3_and_array_4way",
        td_depth3_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_td.kernel_canonical, rep_td.jit_pre_pe_canonical);
    assert_eq!(rep_td.jit_pre_pe_canonical, rep_td.jit_post_pe_canonical);
    assert_eq!(rep_td.jit_post_pe_canonical, rep_td.aot_canonical);
    assert!(
        rep_td
            .aot_canonical
            .starts_with("tuple:(int:1,array:[int:10,atom:")
    );
    assert!(rep_td.aot_canonical.ends_with(",int:1012)"));
    Ok(())
}

#[test]
fn homogeneous_union_len_and_any_wire_tag_oracle_normalization_4way() -> TestRes {
    // 1. Homogeneous union `.len` / `len(...)` 4-way parity:
    let union_len_src = r#"
run_scan_len(d: int) -> int = {
    local ys = [10, 20, 30].scan(0, (a, x) -> a + (x div d)) else #divByZero -> [99];
    ys.len * 10 + len(ys)
};
main() -> (int, int) = (run_scan_len(2), run_scan_len(0));
"#;
    assert_4way(
        "homogeneous_union_len_4way",
        union_len_src,
        "tuple:(int:33,int:11)",
    )?;

    // 2. `main() -> Any` returning `[int]`, `Set(int)`, `Set()`, and nested `(Any, Any)`
    //    normalizes ambiguous kernel collection tags and enforces full canonical parity!
    let any_scan_src = r#"
f(n: int) -> Any = [n, 2, 3].scan(0, (+));
main() -> Any = (f(1), Set(10, 20, 30), Set(), Map((5, 5)), "q\"e\\s array:[1] set:{2}");
"#;
    assert_4way(
        "any_collection_wire_tag_norm_4way",
        any_scan_src,
        "tuple:(array:[int:1,int:3,int:6],set:{int:10,int:20,int:30},set:{},map:{int:5=>int:5},str:\"q\\\"e\\\\s array:[1] set:{2}\")",
    )?;
    let info = zed_driver::inspect_compiled_function(
        "main() -> int = 42;\n",
        "main",
        &zed_codegen::InspectConfig::default(),
    )?;
    assert!(!info.clif.is_empty());
    Ok(())
}

#[test]
fn set_equals_identity_map_4way_parity() -> TestRes {
    // `Set(K)` is the partial self-map `K ->? K`, so a set equals the identity map on
    // the same keys under `==` (`rt_cmp.rs`), nested equality, key dedup, lookup, sort,
    // `diff`, and widened `Map` operations (`.keys`, `.values`, `.set`, `.remove`).
    let cases = [
        (
            "set_map_eq",
            "Set(1, 2) == Map((1, 1), (2, 2))",
            "bool:true",
        ),
        (
            "set_map_ne",
            "Set(1, 2) == Map((1, 2), (2, 1))",
            "bool:false",
        ),
        (
            "nested_set_map_eq",
            "Set(Set(1, 2)) == Map((Map((1, 1), (2, 2)), Map((1, 1), (2, 2))))",
            "bool:true",
        ),
        (
            "set_dedup",
            "Set(Set(1, 2), Map((1, 1), (2, 2))).len",
            "int:1",
        ),
        (
            "map_key_dedup",
            "Map((Set(1, 2), 10), (Map((1, 1), (2, 2)), 20)).len",
            "int:1",
        ),
        (
            "map_key_lookup",
            "Map((Set(1, 2), 10))[Map((1, 1), (2, 2))] else #notFound -> 0",
            "int:10",
        ),
        (
            "sort_order",
            "Seq(Map((2, 2)), Set(1)).sortBy(x -> x)",
            "array:[set:{int:1},map:{int:2=>int:2}]",
        ),
        (
            "nested_diff_eq",
            "Map((9, Set(1, 2))).diff(Map((9, Map((1, 1), (2, 2)))))",
            "map:{}",
        ),
        (
            "nested_diff_ne",
            "Map((9, Set(1, 2))).diff(Map((9, Map((1, 99), (2, 2))))).len",
            "int:1",
        ),
    ];
    for (tag, expr, want) in cases {
        assert_4way(tag, &format!("main() -> Any = {expr};\n"), want)?;
    }

    // Heap-allocated `Utf8String` keys in `Set` vs identity `Map` equality, lookup, and `diff`
    // verifying `live_objects() == 0` across all 4 tiers.
    let heap_set_map_src = r#"
main() -> (bool, int, Map(int, Any)) = {
    local s = Set("a", "b");
    local m = Map(("a", "a"), ("b", "b"));
    local eq = s == m;
    local v = Map((s, 7))[m] else #notFound -> 0;
    local d = Map((9, s)).diff(Map((9, m)));
    (eq, v, d)
};
"#;
    assert_4way(
        "heap_set_map_eq_lookup_diff_4way",
        heap_set_map_src,
        "tuple:(bool:true,int:7,map:{})",
    )?;
    Ok(())
}

#[test]
fn discard_top_down_set_and_heterogeneous_union_4way_parity() -> TestRes {
    // 1. Mixed scalar-or-map child `Map(int, int | Map(int, int))`:
    //    tuple keypath `(1, 2)` is reachable and matches `k != (1, 2)` and `k == 1 || k == 2`
    //    identically across all 4 tiers.
    let mixed_src = r#"
by_not_tuple(m: Map(int, int | Map(int, int))) -> Map(int, int | Map(int, int)) =
    discardTopDown(m, (k, _v) -> k != (1, 2));
by_keys(m: Map(int, int | Map(int, int))) -> Map(int, int | Map(int, int)) =
    discardTopDown(m, (k, _v) -> k == 1 || k == 2);
main() -> (bool, Map(int, int | Map(int, int))) = {
    local m: Map(int, int | Map(int, int)) = Map((1, Map((2, 3))), (2, 9));
    local a = by_not_tuple(m);
    local b = by_keys(m);
    (a == b, a)
};
"#;
    assert_4way(
        "discard_top_down_mixed_union_4way",
        mixed_src,
        "tuple:(bool:true,map:{int:1=>map:{},int:2=>int:9})",
    )?;

    // 2. `Set` receiver under `discardTopDown` descends into nested maps/sets identically
    //    to `zed-kernel`, producing a `Map` when child entries change.
    let set_td_src = r#"
main() -> (Map(Map(int, int), Map(int, int)), Map(int, int)) = {
    local s = Set(Map((1, 10), (2, 20)));
    local a = s.discardTopDown((_k, v) -> v != 20);
    local b = Set(1, 2, 3).discardTopDown(x -> x > 1);
    (a, b)
};
"#;
    assert_4way(
        "discard_top_down_set_4way",
        set_td_src,
        "tuple:(map:{map:{int:1=>int:10,int:2=>int:20}=>map:{int:1=>int:10}},map:{int:2=>int:2,int:3=>int:3})",
    )?;

    // 3. `Range(int) | #err` child union descends into `Range` while preserving `#err` leaf.
    let rng_union_src = r#"
run(m: Map(int, Range(int) | #err)) -> Map(int, (int ->? int) | #err) =
    discardTopDown(m, (k, _v) -> k != (1, 1));
main() -> Map(int, (int ->? int) | #err) = {
    local m: Map(int, Range(int) | #err) = Map((1, 1..=3), (2, #err));
    run(m)
};
"#;
    let rep_rng = verify_differential(
        "discard_top_down_range_err_union_4way",
        rng_union_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep_rng.jit_pre_pe_canonical, rep_rng.jit_post_pe_canonical);
    assert_eq!(rep_rng.jit_post_pe_canonical, rep_rng.aot_canonical);
    assert!(rep_rng.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(
        rep_rng
            .aot_canonical
            .contains("int:1=>map:{int:2=>int:2,int:3=>int:3}")
    );
    Ok(())
}

#[test]
fn wildcard_tuple_inter_diff_mu_any_neg_4way_parity() -> TestRes {
    let cases = [
        (
            "wild_tuple_inter",
            "f(x: ((int, int | #boom) & (int, Any))) -> int | #boom = { local a, _ = x; a };\nmain() -> int | #boom = f((42, #boom));\n",
        ),
        (
            "wild_tuple_diff",
            "f(x: ((int, int | #boom) \\ (bool, bool))) -> int | #boom = { local a, _ = x; a };\nmain() -> int | #boom = f((42, #boom));\n",
        ),
        (
            "wild_tuple_mu",
            "type RecPair = (int, int | #boom) | (int, RecPair);\nf(x: RecPair) -> int | #boom = { local a, _ = x; a };\nmain() -> int | #boom = f((42, #boom));\n",
        ),
        (
            "wild_tuple_neg_inter",
            "f(x: ((int, int | #boom) & !(bool, bool))) -> int | #boom = { local a, _ = x; a };\nmain() -> int | #boom = f((42, #boom));\n",
        ),
        (
            "wild_tuple_any_slot",
            "f(x: (int, Any)) -> int | #_ = { local a, _ = x; a };\nmain() -> int | #_ = f((42, #boom));\n",
        ),
        (
            "wild_tuple_neg_slot",
            "f(x: (int, !int)) -> int | #_ = { local a, _ = x; a };\nmain() -> int | #_ = f((42, #boom));\n",
        ),
    ];
    for (tag, src) in cases {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        assert!(
            rep.aot_canonical.starts_with("atom:"),
            "{tag}: expected #boom atom propagation, got {}",
            rep.aot_canonical
        );
    }
    Ok(())
}

#[test]
fn r4_03_full_signed_i64_range_slice_by_key_4way_parity() -> TestRes {
    // Full 2^64 signed inclusive range `i64::MIN..=i64::MAX` must NOT overflow u64 cardinality
    // into `#allocFailed` on native JIT/AOT; all 4 tiers return `[4, 5, 6]` with zero leaks!
    let cases = [
        (
            "full_i64_min_max_range_slice_by_key_4way",
            "main() -> [int] = ((-9223372036854775807 - 1)..=9223372036854775807).sliceByKey(x -> x, 4..=6);\n",
            "array:[int:4,int:5,int:6]",
        ),
        (
            "empty_array_slice_by_key_4way",
            "main() -> [int] = { local xs: [int] = []; xs.sliceByKey(x -> x, 1..=3) };\n",
            "array:[]",
        ),
        (
            "array_key_fn_slice_4way",
            "main() -> [int] = [10, 20, 30].sliceByKey(x -> x, 20..=30);\n",
            "array:[int:20,int:30]",
        ),
        (
            "empty_range_slice_by_key_4way",
            "f(a: int, b: int) -> [int] = (a..<b).sliceByKey(1..=3);\nmain() -> [int] = f(5, 3);\n",
            "array:[]",
        ),
        (
            "open_upper_range_slice_by_key_4way",
            "main() -> [int] = (1..=5).sliceByKey(3..);\n",
            "array:[int:3,int:4,int:5]",
        ),
        (
            "pset_fallible_slice_by_key_4way",
            "main() -> Set(int) | #divByZero = Set(2).sliceByKey(x -> 100 div x, 15..=60);\n",
            "set:{int:2}",
        ),
        (
            "pset_bare_open_slice_by_key_4way",
            "main() -> Set(int) = Set(1, 2, 3, 4).sliceByKey(2..);\n",
            "set:{int:2,int:3,int:4}",
        ),
        (
            "pvec_open_upper_slice_by_key_4way",
            "main() -> [int] = [10, 20, 30].sliceByKey(x -> x, 20..);\n",
            "array:[int:20,int:30]",
        ),
        (
            "pvec_desc_open_and_bounded_slice_4way",
            "main() -> ([int], [int]) = { local xs = [30, 20, 10].sortByDesc(x -> x); (xs.sliceByKey(20..), xs.sliceByKey(15..=25)) };\n",
            "tuple:(array:[int:30,int:20],array:[int:20])",
        ),
        (
            "range_key_fn_open_upper_slice_4way",
            "main() -> [int] = (1..=5).sliceByKey(x -> x, 3..);\n",
            "array:[int:3,int:4,int:5]",
        ),
    ];
    for (tag, src, want) in cases {
        let rep = verify_differential(tag, src, &OracleConfig::default())?;
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical, "{tag}");
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical, "{tag}");
        assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES, "{tag}");
        assert_eq!(rep.kernel_canonical, want, "{tag}");
        assert_eq!(rep.aot_canonical, want, "{tag}");
    }
    Ok(())
}
