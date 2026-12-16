//! `R3-03a2` / `wire-zed-opt-pipeline`: regression programs for law side
//! conditions that wiring the middle end into `compile_source` exposed.
//!
//! Before the fixes, each program below produced a different result under the
//! `Release` middle end than unoptimized, while its certificate still replayed,
//! because the replay checker mirrors the same side condition:
//! - Law 1 / Law 10 accepted a reindex as the identity from a singleton-domain
//!   injectivity witness, which only proves injectivity;
//! - Law 4 dropped a `discardTopDown` that rebuilds nested `Range`/`Set`
//!   values as `Map`s;
//! - Law 6 distributed an index-aware predicate over `SeqConcat`, which shifts
//!   right-operand positions;
//! - Law 16 bubbled a failure atom through prims that do not propagate atoms
//!   (range/map/set/array lookups, collection updates, scans).
//!
//! The last program is the opposite case: Law 3 is sound there, but the
//! certificate replay rejected it, because an in-place replay commit did not
//! rewrite a keypath `source` that named the replaced reindex output.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{
    CompileConfig, DiagFormat, MiddleEndLevel, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

/// JIT output of `src` at `level`, plus the number of middle-end rewrites.
fn run_at(src: &str, level: MiddleEndLevel) -> Result<(String, usize), Box<dyn Error>> {
    let unit = compile_source("p.zed", src, CompileConfig::at(level))?;
    assert!(!unit.has_errors(), "[{level:?}] compile errors");
    let rewrites = unit.middle_end.map_or(0, |r| r.rewrites());
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    Ok((out.canonical, rewrites))
}

/// `Release` agrees with `Off` on `src`, which prints `expected`; returns the
/// `Release` rewrite count.
fn assert_parity(src: &str, expected: &str) -> Result<usize, Box<dyn Error>> {
    let (off, _) = run_at(src, MiddleEndLevel::Off)?;
    assert_eq!(off, expected);
    let (release, rewrites) = run_at(src, MiddleEndLevel::Release)?;
    assert_eq!(release, off, "Release middle end changed the result");
    Ok(rewrites)
}

#[test]
fn law1_shifting_reindex_is_not_identity() -> TestRes {
    let src = "main() -> Map(int, int) =\n    \
               Map((1, 7)).reindex(k -> k + 1).where(v -> #boundary);\n";
    assert_parity(src, "map:{int:2=>int:2}")?;
    Ok(())
}

#[test]
fn law4_keeps_nested_range_rebuild() -> TestRes {
    let src = "filter_ranges(nested: Map(int, Range(int))) -> Map(int, int ->? int) =\n    \
               discardTopDown(nested, (k, v) -> true);\n\n\
               main() -> Map(int, int ->? int) = \
               filter_ranges(Map((1, 1..=2), (2, 10..=11)));\n";
    assert_parity(
        src,
        "map:{int:1=>map:{int:1=>int:1,int:2=>int:2},int:2=>map:{int:10=>int:10,int:11=>int:11}}",
    )?;
    Ok(())
}

/// Law 6 probe: `cat.filter((i, x) -> ...)` over `s1.concat(s2)`.
const LAW6_SEQ: &str = r#"
main() -> int = {
    s1 = Seq(10, 20, 30);
    s2 = Seq(40, 50);
    cat = s1.concat(s2);
    sl_excl = cat.slice(1..<4);
    sl_incl = cat.slice(1..=3);
    sl_pos = cat.slice(1, 4);
    tk = cat.take(2);
    dr = cat.drop(3);
    rsum_i = cat.rangeSummary(1, 4);
    rsum_r = cat.rangeSummary(1..=3);
    fsum = Seq(1.5, 2.25, 0.25).rangeSummary(0, 3);
    f_ok = if fsum == 4.0 { 1 } else { 0 };

    raw = Seq(30, 10, 20, 10, 30);
    s_asc = raw.sort();
    s_pruned = s_asc.sort();
    s_rev = s_asc.sortByDesc(x -> x);
    rev_direct = s_asc.reverse;
    b_rev = Bytes(1, 2, 3).reverse;
    b_ok = if b_rev == Bytes(3, 2, 1) { 1 } else { 0 };

    pairs = [(1, 10), (2, 1), (1, 20)];
    stable = pairs.sortBy(p -> p[0]);
    st0 = stable[0];
    st1 = stable[1];

    chunks = Seq(10, 12, 21, 25, 11).chunkBy(x -> x / 10);
    m = Map((3, 300), (1, 100), (2, 200));
    ov = m.orderedValues;

    flt1 = cat.filter(x -> x >= 30);
    flt2 = cat.filter((i, x) -> i >= 1 && x <= 40);
    sflt = Set(1, 2, 3, 4).filter(x -> x > 2);

    k_asc = s_asc.sliceByKey(10..=20);
    k_desc = s_rev.sliceByKey(10..=20);
    k_fn = stable.sliceByKey(p -> p[0], 1, 1);
    k_map = m.sliceByKey(2, 3);
    k_set = Set(1, 2, 3, 4, 5).sliceByKey(2..<5);

    eq_sl = if sl_excl == sl_incl && sl_incl == sl_pos { 1 } else { 0 };
    eq_pr = if s_pruned == s_asc && s_rev == rev_direct { 1 } else { 0 };
    eq_tk = if tk == [10, 20] && dr == [40, 50] { 1 } else { 0 };
    rsum_i + rsum_r + f_ok + b_ok + st0[1] + st1[1] + chunks.len + ov.len
        + flt1.len + flt2.len + sflt.len + k_asc.len + k_desc.len + k_fn.len
        + k_map.len + k_set.len + eq_sl + eq_pr + eq_tk
};
"#;

/// Law 16 probe: atoms reaching interval matches and tuple projections.
const LAW16_MATCH: &str = r#"
f_str(x: int | Utf8String) -> int = match x {
    ((0..=3) | (4..=7)) -> 1,
    _ -> 0,
};

f_err(x: int | #err) -> int = match x {
    ((0..=3) | (4..=7)) -> 1,
    #err -> 2,
    _ -> 0,
};

f_nested(p: (int | #err, bool)) -> int = match p {
    (((0..=3) | (4..=7)), true) -> 1,
    (#err, true) -> 2,
    _ -> 0,
};

main() -> (int, int, int, int, int, int, int, int, int) = (
    f_str("hello"),
    f_str(5),
    f_str(9),
    f_err(#err),
    f_err(2),
    f_err(9),
    f_nested((5, true)),
    f_nested((#err, true)),
    f_nested((5, false)),
);
"#;

/// Law 16 probe: atoms reaching lookups and collection updates.
const LAW16_COLLECTIONS: &str = r#"
test_atoms(r_hi: Range(int[10..=20])) -> int = {
    s: Set(#red | #blue) = Set(#red, #blue);
    s2 = s.insert(#green).remove(#red);
    in_s = if #blue in s2 && #red not in s2 && s2.contains(#green) { 1 } else { 0 };
    s_hit = match s2[#blue] { #blue -> 10, _ -> 0 };

    m: Map(#red | #blue, #ok | #err) = Map((#red, #ok), (#blue, #err));
    m2 = m.set(#green, #ok).remove(#red);
    in_m = if #green in m2 && #red not in m2 && m2.contains(#blue) { 1 } else { 0 };
    m_hit = match m2[#green] { #ok -> 20, _ -> 0 };
    m_get = match m2.get(#blue) { #err -> 30, _ -> 0 };

    arr = [#red].push(#blue);
    arr2 = arr.set(0, #green);
    a_hit = match arr2[0] { #green -> 40, _ -> 0 };

    r0 = r_hi[0] else #outOfBounds -> -1;
    r_oob = (10..=20)[11] else #outOfBounds -> 5;
    r_open = (100..)[5] else #outOfBounds -> 0;
    in_s + s_hit + in_m + m_hit + m_get + a_hit + r0 + r_oob + r_open
};

test_bubble(cond: bool) -> int = {
    mv = if cond { Map((1, 10)) } else { #none };
    sv = if cond { Set(1, 2) } else { #none };
    bv = if cond { Bytes(1, 2) } else { #none };
    av = if cond { [1, 2] } else { #none };
    rv = if cond { 0..=4 } else { #none };
    g1 = (mv[1] else #notFound -> 0) else #none -> 1;
    g2 = (av.push(3)).len else #none -> 2;
    g3 = (av ++ [4]).len else #none -> 3;
    g4 = (bv ++ Bytes(3)).len else #none -> 4;
    g5 = (sv.insert(3)).len else #none -> 5;
    g6 = (rv.slice(0, 2)).len else #none -> 6;
    g7 = (sv.union(sv)).len else #none -> 7;
    g8 = (mv.set(2, 20).remove(1)).len else #none -> 8;
    g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8
};

main() -> int = test_atoms(10..=20) + test_bubble(false) + test_bubble(true);
"#;

#[test]
fn law6_keeps_index_aware_filter_over_concat() -> TestRes {
    assert_parity(LAW6_SEQ, "int:242")?;
    Ok(())
}

#[test]
fn law16_stops_at_interval_matches() -> TestRes {
    assert_parity(
        LAW16_MATCH,
        "tuple:(int:0,int:1,int:0,int:2,int:1,int:0,int:1,int:2,int:0)",
    )?;
    Ok(())
}

#[test]
fn law16_stops_at_lookups_and_collection_updates() -> TestRes {
    assert_parity(LAW16_COLLECTIONS, "int:285")?;
    Ok(())
}

#[test]
fn law3_replay_follows_keypath_source() -> TestRes {
    let src = "main() -> Map(int, Map(int, Utf8String)) =\n    \
               Map((10, \"a\"), (20, \"b\")).reindex(k -> k + 1).group(v -> 0);\n";
    let rewrites = assert_parity(
        src,
        "map:{int:0=>map:{int:11=>str:\"a\",int:21=>str:\"b\"}}",
    )?;
    assert!(rewrites > 0, "Law 3 no longer fires");
    Ok(())
}

/// Runs 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF`)
/// across `Off`, `Debug`, and `Release` and checks `expected`.
fn assert_four_way_all_levels(
    tag: &str,
    src: &str,
    expected: &str,
) -> Result<usize, Box<dyn Error>> {
    let mut release_rewrites = 0usize;
    for level in [
        MiddleEndLevel::Off,
        MiddleEndLevel::Debug,
        MiddleEndLevel::Release,
    ] {
        let unit = compile_source(tag, src, CompileConfig::at(level))?;
        assert!(
            !unit.has_errors(),
            "[{tag} {level:?}] compile errors:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        if level == MiddleEndLevel::Release {
            release_rewrites = unit.middle_end.map_or(0, |r| r.rewrites());
        }
        let cfg = OracleConfig {
            middle_end: level,
            ..OracleConfig::default()
        };
        let rep = verify_differential(&format!("{tag}_{level:?}"), src, &cfg)?;
        assert_eq!(rep.kernel_canonical, expected, "[{tag} {level:?}]");
        assert_eq!(rep.jit_pre_pe_canonical, expected, "[{tag} {level:?}]");
        assert_eq!(rep.jit_post_pe_canonical, expected, "[{tag} {level:?}]");
        assert_eq!(rep.aot_canonical, expected, "[{tag} {level:?}]");
        assert!(
            rep.aot_size_bytes < zed_driver::MAX_STANDALONE_AOT_BYTES,
            "[{tag} {level:?}] ELF too large: {}",
            rep.aot_size_bytes
        );
    }
    Ok(release_rewrites)
}

#[test]
fn law1_identity_reindex_preserves_repr_for_array_range_set_and_fires_on_map() -> TestRes {
    // Non-Map receivers MUST NOT have identity reindex elided: both direct tagged
    // output and downstream Map-consuming operations must match across all levels.
    assert_four_way_all_levels(
        "l1_arr_raw",
        "main() -> Map(int, int) = [8, 9].reindex(k -> k);\n",
        "map:{int:0=>int:8,int:1=>int:9}",
    )?;
    assert_four_way_all_levels(
        "l1_arr_set",
        "main() -> Map(int, int) = [8, 9].reindex(k -> k).set(5, 99);\n",
        "map:{int:0=>int:8,int:1=>int:9,int:5=>int:99}",
    )?;
    assert_four_way_all_levels(
        "l1_rng_raw",
        "main() -> Map(int, int) = (3..=6).reindex(k -> k);\n",
        "map:{int:3=>int:3,int:4=>int:4,int:5=>int:5,int:6=>int:6}",
    )?;
    assert_four_way_all_levels(
        "l1_rng_set",
        "main() -> Map(int, int) = (3..=6).reindex(k -> k).set(9, 42);\n",
        "map:{int:3=>int:3,int:4=>int:4,int:5=>int:5,int:6=>int:6,int:9=>int:42}",
    )?;
    assert_four_way_all_levels(
        "l1_set_raw",
        "main() -> Map(int, int) = Set(2, 3).reindex(k -> k);\n",
        "map:{int:2=>int:2,int:3=>int:3}",
    )?;
    assert_four_way_all_levels(
        "l1_set_set",
        "main() -> Map(int, int) = Set(2, 3).reindex(k -> k).set(9, 42);\n",
        "map:{int:2=>int:2,int:3=>int:3,int:9=>int:42}",
    )?;
    // Positive Map control: Law 1 MUST still fire on an actual Map receiver.
    let map_rewrites = assert_four_way_all_levels(
        "l1_map_pos",
        "main() -> Map(int, int) = Map((1, 8), (2, 9)).reindex(k -> k);\n",
        "map:{int:1=>int:8,int:2=>int:9}",
    )?;
    assert!(
        map_rewrites > 0,
        "Law 1 should still fire on Map identity reindex"
    );
    Ok(())
}

#[test]
fn cryptosafe_blocks_and_methods_skip_middle_end_with_zero_rewrites() -> TestRes {
    let block_src = "mix(x: int with taint(#secret)) -> int = @cryptosafe {\n\
                     \x20   a = bitAnd(x, 255);\n\
                     \x20   _dead = a * 3;\n\
                     \x20   a + 9\n\
                     };\n\
                     main() -> int = mix(7);\n";
    let method_src = "struct Mask { tag: int }\n\
                      @cryptosafe\n\
                      Mask.mix(x: int with taint(#secret)) -> int = {\n\
                      \x20   a = bitAnd(x, 255);\n\
                      \x20   _dead = a * 3;\n\
                      \x20   a + 9\n\
                      };\n\
                      main() -> int = Mask(tag: 5).mix(7);\n";

    for (tag, src, expected, has_main_decl) in [
        ("crypto_block", block_src, "int:16", true),
        ("crypto_method", method_src, "int:16", true),
        (
            "crypto_top_annot",
            "@cryptosafe { a = 7; _dead = a * 3; a + 9 };\n",
            "int:16",
            false,
        ),
        (
            "crypto_top_nested",
            "0 + @cryptosafe { a = 7; _dead = a * 3; a + 9 };\n",
            "int:16",
            false,
        ),
    ] {
        let off = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Off))?;
        let rel = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
        assert!(
            !rel.has_errors(),
            "[{tag}] compile errors:\n{}",
            rel.render_diagnostics(DiagFormat::Plain)
        );
        let res = rel.residual().ok_or("missing residual")?;
        assert!(
            !res.residual_module.cryptosafe_funcs.is_empty(),
            "[{tag}] cryptosafe_funcs was empty"
        );
        let rep = rel.middle_end.ok_or("missing middle_end report")?;
        assert_eq!(rep.rewrites(), 0, "[{tag}] {rep}");
        assert_eq!(rep.egraph_merges, 0, "[{tag}] {rep}");
        let off_mod = &off.residual().ok_or("missing off")?.residual_module;
        let all_cs = res.residual_module.cryptosafe_funcs.len() == res.residual_module.funcs.len();
        if all_cs {
            assert!(!rep.applied, "[{tag}] expected skipped, got {rep}");
            assert_eq!(rep.skipped, Some("cryptosafe_funcs"), "[{tag}] {rep}");
            assert_eq!(rep.nodes_before, rep.nodes_after, "[{tag}] {rep}");
            assert_eq!(
                res.residual_module.nodes.len(),
                off_mod.nodes.len(),
                "[{tag}] node count"
            );
        } else {
            assert!(
                rep.applied && rep.skipped.is_none(),
                "[{tag}] expected Wave O1-B per-fn: {rep}"
            );
            for &fid in &res.residual_module.cryptosafe_funcs {
                let r_rel = res.residual_module.funcs.get(fid).ok_or("rel fn")?.body;
                let r_off = off_mod.funcs.get(fid).ok_or("off fn")?.body;
                let n_rel = res
                    .residual_module
                    .regions
                    .get(r_rel)
                    .ok_or("rel reg")?
                    .nodes
                    .len();
                let n_off = off_mod.regions.get(r_off).ok_or("off reg")?.nodes.len();
                assert_eq!(n_rel, n_off, "[{tag}] @cryptosafe fn {fid:?} mutated");
            }
        }
        if has_main_decl {
            assert_four_way_all_levels(tag, src, expected)?;
        } else {
            let jit = zed_driver::run_jit(&rel, &zed_driver::RunConfig::default(), None)?;
            assert_eq!(jit.canonical, expected, "[{tag}] top-expr JIT mismatch");
        }
    }
    Ok(())
}

#[test]
fn surface_reduce_operator_four_way_parity_and_type_errors() -> TestRes {
    assert_four_way_all_levels(
        "red_arr_add",
        "main() -> int = [1, 2, 3] >< (+);\n",
        "int:6",
    )?;
    assert_four_way_all_levels(
        "red_dyn_arr",
        "sum_or_zero(xs: Vec(int)) -> int = xs >< (+) else #empty -> 0;\n\
         main() -> (int, int, int) = (sum_or_zero([]), sum_or_zero([7]), sum_or_zero([10, 20, 30]));\n",
        "tuple:(int:0,int:7,int:60)",
    )?;
    assert_four_way_all_levels("red_rng_mul", "main() -> int = (1..=4) >< (*);\n", "int:24")?;
    assert_four_way_all_levels(
        "red_set_add",
        "main() -> int = Set(2, 3, 5) >< (+) else #empty -> 0;\n",
        "int:10",
    )?;
    assert_four_way_all_levels(
        "red_map_add",
        "main() -> int = Map((1, 10), (2, 20)) >< (+) else #empty -> 0;\n",
        "int:30",
    )?;
    assert_four_way_all_levels(
        "red_nonassoc_sub",
        "main() -> int = [10, 3, 2] >< ((a, b) -> a - b);\n",
        "int:5",
    )?;
    assert_four_way_all_levels(
        "red_lambda",
        "main() -> int = [1, 2, 3] >< ((a, b) -> a * 10 + b);\n",
        "int:123",
    )?;
    assert_four_way_all_levels(
        "red_bool_str",
        "main() -> (bool, bool, Utf8String) = (\n\
         \x20   [true, false, true] >< (&&),\n\
         \x20   [false, true] >< (||),\n\
         \x20   [\"a\", \"b\", \"c\"] >< (++)\n\
         );\n",
        "tuple:(bool:false,bool:true,str:\"abc\")",
    )?;
    assert_four_way_all_levels(
        "red_empty_lit",
        "main() -> int = [] >< (+) else #empty -> 99;\n",
        "int:99",
    )?;
    assert_four_way_all_levels(
        "red_edges_runtime",
        "pick_coll(flag: bool) -> Vec(int) | Set(int) = if flag { [2, 3] } else { Set(1, 2, 3) };\n\
         pick_atom_lhs(flag: bool) -> int = (if flag { [4, 5] } else { #none }) >< (+) else #none -> -1;\n\
         pick_atom_rhs(flag: bool) -> int = [4, 5] >< (if flag { ((a, b) -> a + b) } else { #none }) else #none -> -3;\n\
         div_reduce(xs: Vec(int)) -> int = (xs >< ((a, b) -> a / b) else #divByZero -> -4) else #empty -> -5;\n\
         fdiv_reduce() -> f64 = [8.0, 2.0, 2.0] >< ((a, b) -> a / b);\n\
         main() -> (int, int, int, int, int, int, int, int, int, f64) = (\n\
         \x20   (1..<4) >< (+),\n\
         \x20   (4..=1) >< (+) else #empty -> 77,\n\
         \x20   pick_coll(true) >< (+) else #empty -> 0,\n\
         \x20   pick_coll(false) >< (+) else #empty -> 0,\n\
         \x20   pick_atom_lhs(false),\n\
         \x20   pick_atom_rhs(false),\n\
         \x20   div_reduce([20, 2, 0, 5]),\n\
         \x20   ([[(1, 2)], [(3, 4)]] >< (++)).len,\n\
         \x20   ([Bytes(1, 2), Bytes(3)] >< (++)).len,\n\
         \x20   fdiv_reduce()\n\
         );\n",
        "tuple:(int:6,int:77,int:5,int:6,int:-1,int:-3,int:-4,int:2,int:3,f64:0x4000000000000000)",
    )?;

    // Additional surface `><` typing & kernel lowering coverage (`f32`/`rat` division,
    // `BoolLit`, annotated/dynamic ranges, open records, empty union, and `any` receiver).
    assert_four_way_all_levels(
        "red_f32_bool_ann_rec",
        "fdiv32(xs: Vec(f32)) -> f32 = xs >< ((a, b) -> a / b) else #empty -> 0.0f32;\n\
         rng_ab(a: int, b: int) -> int = (a..=b) >< (+) else #empty -> 0;\n\
         rng_var(a: int, b: int) -> int = { r = a..=b; r >< (+) else #empty -> 0 };\n\
         empty_u(flag: bool) -> int = (if flag { [] } else { Set() }) >< (+) else #empty -> 42;\n\
         sum_rec(xs: Vec({ x: int })) -> { x: int } = xs >< ((a, b) -> ({ x: a.x + b.x })) else #empty -> ({ x: 0 });\n\
         main() -> (bool, int, int, int, int, int, f32) = (\n\
         \x20   [true] >< (&&),\n\
         \x20   (@pure (1..=3)) >< (+),\n\
         \x20   rng_ab(2, 4),\n\
         \x20   rng_var(2, 4),\n\
         \x20   empty_u(true),\n\
         \x20   sum_rec([({ x: 3 }), ({ x: 4 })]).x,\n\
         \x20   fdiv32([8.0f32, 2.0f32])\n\
         );\n",
        "tuple:(bool:true,int:6,int:9,int:9,int:42,int:7,f64:0x4010000000000000)",
    )?;
    let rat_unit = compile_source(
        "red_rat_div.zed",
        "fdiv_rat(xs: Vec(rat)) -> rat | #divByZero = xs >< ((a, b) -> a / b) else #empty -> 0r;\nmain() -> int = 0;\n",
        CompileConfig::default(),
    )?;
    assert!(
        !rat_unit.has_errors(),
        "[red_rat_div.zed] unexpected errors:\n{}",
        rat_unit.render_diagnostics(DiagFormat::Plain)
    );

    // Negative typecheck controls: unhandled `#empty`, infinite range, bad receiver, bad reducers.
    let bad_cases = [
        (
            "red_bad_empty.zed",
            "f(xs: Vec(int)) -> int = xs >< (+);\nmain() -> int = f([1]);\n",
        ),
        (
            "red_bad_inf.zed",
            "main() -> int = (1..) >< ((a, b) -> a + b) else #empty -> 0;\n",
        ),
        (
            "red_bad_inf_map.zed",
            "f(m: int .. int -> int) -> int = m >< ((a, b) -> a + b) else #empty -> 0;\nmain() -> int = 0;\n",
        ),
        (
            "red_bad_union_recv.zed",
            "f(xs: Vec(int) | int) -> int = xs >< (+) else #empty -> 0;\nmain() -> int = 0;\n",
        ),
        (
            "red_bad_recv.zed",
            "main() -> int = 42 >< ((a, b) -> a + b);\n",
        ),
        (
            "red_bad_any_recv.zed",
            "f_any(x: Any) -> Any = x >< (+) else #empty -> 0;\nmain() -> int = 0;\n",
        ),
        ("red_bad_op.zed", "main() -> int = [1, 2] >< (==);\n"),
        (
            "red_bad_nonassoc_sub.zed",
            "main() -> int = [10, 3, 2] >< (-);\n",
        ),
        (
            "red_bad_nonassoc_div.zed",
            "main() -> f64 = [8.0, 2.0] >< (/);\n",
        ),
        (
            "red_bad_empty_op.zed",
            "main() -> int = [] >< (==) else #empty -> 0;\n",
        ),
        (
            "red_bad_empty_fn.zed",
            "main() -> int = [] >< 5 else #empty -> 0;\n",
        ),
        ("red_bad_fn.zed", "main() -> int = [1, 2] >< 5;\n"),
        (
            "red_bad_arity.zed",
            "main() -> int = [1, 2] >< ((a) -> a);\n",
        ),
        (
            "red_bad_feedback.zed",
            "main() -> int = [1, 2] >< ((a, b) -> \"oops\");\n",
        ),
        (
            "red_bad_param_ty.zed",
            "f(a: Utf8String, b: Utf8String) -> Utf8String = a ++ b;\nmain() -> int = [1, 2] >< f;\n",
        ),
        (
            "red_bad_rec.zed",
            "main() -> int = [{ x: 1 }, { x: 2 }] >< ((a, b) -> { x: a.x + b.x });\n",
        ),
    ];
    for (tag, src) in bad_cases {
        let unit = compile_source(tag, src, CompileConfig::default())?;
        assert!(unit.has_errors(), "[{tag}] expected typecheck error");
        if tag == "red_bad_inf_map.zed" {
            let rendered = unit.render_diagnostics(DiagFormat::Plain);
            assert!(
                rendered.contains("cannot reduce an infinite map"),
                "[{tag}] unexpected diag: {rendered}"
            );
        }
    }
    Ok(())
}
