//! End-to-end `R3-01` Part 2 (`coll-codegen`) 4-way differential oracle suite:
//! proves `zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF (< 1 MB)`
//! with `max_check_executions == 1`, zero RC leaks (`live_objects == 0`), and
//! zero compiler/kernel symbols across `Vec`, `Map`, `Set`, `Bytes`, and `Range`.

use std::collections::BTreeMap;
use std::error::Error;

use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, OracleConfig, format_word_canonical, format_word_surface,
    kernel_to_word, values_bit_identical, verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::{Closure, IntRange, TermId, Value};
use zed_num::{CanonF64, Int};
use zed_rt::{OwnedWord, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way(tag: &str, src: &str, want_canon: Option<&str>) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "AOT binary for `{tag}` was {} bytes (>= 1 MB)",
        rep.aot_size_bytes
    );
    if let Some(want) = want_canon {
        assert_eq!(rep.aot_canonical, want, "canonical mismatch on `{tag}`");
    }
    Ok(())
}

#[test]
fn r3_collections_full_4way_parity_all_five_carriers() -> TestRes {
    let src = r#"
test_vec(v: Vec(int)) -> int = {
    local v1 = v.push(40);
    local v2 = v1.set(0, 100) else #outOfBounds -> v1;
    local v3 = v2 ++ [50, 60];
    local s = v3.slice(0, 4);
    local empty_sl = v3.slice(9, 2);
    local last = match s.pop() { (_, x) -> x, #empty -> 0 };
    local empty_pop = match empty_sl.pop() { (_, x) -> x, #empty -> 13 };
    local a = [10, 20, 30];
    local total_elem = a[1];
    local miss_elem = v3[9] else #outOfBounds -> 7;
    local eq_v = if [100, 2, 3, 40] == s { 1 } else { 0 };
    total_elem + miss_elem + len(v3) + v3.len + s.count + last + empty_pop + eq_v
};

test_map() -> int = {
    local empty_m = Map();
    local e_miss = empty_m[1] else #notFound -> 5;
    local p = (2, 200);
    local m0 = Map((1, 100), p);
    local m1 = m0.set(3, 300);
    local m2 = m1.remove(2);
    local hit = m2[3] else #notFound -> 0;
    local hit_g = m2.get(1) else #notFound -> 0;
    local miss = m2[2] else #notFound -> 11;
    local ks = m2.keys;
    local vs = m2.values;
    local has3 = if 3 in m2 { 1 } else { 0 };
    local no2 = if 2 not in m2 { 1 } else { 0 };
    local has1 = if m2.contains(1) { 1 } else { 0 };
    local eq_m = if m2 == Map((3, 300), (1, 100)) { 1 } else { 0 };
    local k0 = ks[0] else #outOfBounds -> 0;
    local v1 = vs[1] else #outOfBounds -> 0;
    e_miss + hit + hit_g + miss + len(m2) + m2.count + ks.len + vs.len + has3 + no2 + has1 + eq_m + k0 + v1
};

test_set() -> int = {
    local s0 = Set(1, 2);
    local s1 = s0.insert(3);
    local s2 = s1.remove(1);
    local s3 = Set(2, 4);
    local su = s2.union(s3);
    local si = s2.inter(s3);
    local sd = s2.diff(s3);
    local in_ok = if 4 in su { 1 } else { 0 };
    local not_in = if 9 not in su { 1 } else { 0 };
    local has2 = if si.contains(2) { 1 } else { 0 };
    local hit = s2[3] else #notFound -> 0;
    local miss = s2[9] else #notFound -> 6;
    local eq_s = if Set(3, 2) == s2 { 1 } else { 0 };
    len(su) + su.count + si.len + sd.len + in_ok + not_in + has2 + hit + miss + eq_s
};

test_bytes() -> int = {
    local b0 = Bytes(10, 20, 30);
    local b1 = Bytes(40, 50);
    local b2 = b0 ++ b1;
    local b3 = b0.concat(b1);
    local sl = b2.slice(1, 4);
    local clamped = b2.slice(-5, 99);
    local g0 = b2[0] else #outOfBounds -> 0;
    local g1 = sl.get(2) else #outOfBounds -> 0;
    local gm = b2[99] else #outOfBounds -> 9;
    local eq_b = if b2 == b3 && clamped == b2 { 1 } else { 0 };
    local lt_b = if b0 < b1 { 1 } else { 0 };
    len(b2) + sl.len + g0 + g1 + gm + eq_b + lt_b
};

test_range(r_bound: Range(int[0..=5])) -> int = {
    local r = 10..=20;
    local r_ex = 0..<5;
    local r_open = 100..;
    local sl = r.slice(2, 6);
    local in_r = if 15 in r { 1 } else { 0 };
    local out_r = if 99 not in r { 1 } else { 0 };
    local in_o = if 500 in r_open { 1 } else { 0 };
    local hit = r[2] else #outOfBounds -> 0;
    local hit_g = r.get(4) else #outOfBounds -> 0;
    local miss = r[11] else #outOfBounds -> 3;
    local eq_r = if (0..=4) == (0..=4) { 1 } else { 0 };
    len(r) + r_ex.len + sl.len + r_bound.len + in_r + out_r + in_o + hit + hit_g + miss + eq_r
};

main() -> int =
    test_vec([1, 2, 3]) + test_map() + test_set() + test_bytes() + test_range(0..=3);
"#;
    // 658 + 13 (empty_pop) + 1 (eq_v) + 1 (k0) + 300 (v1) = 973
    assert_4way("r3_all_five", src, Some("int:973"))
}

#[test]
fn r3_collections_direct_carrier_returns_and_nested_4way_parity() -> TestRes {
    assert_4way(
        "r3_ret_vec",
        "main() -> [int] = ([10, 20].push(30) ++ [40]).set(1, 99) else #outOfBounds -> [];\n",
        Some("array:[int:10,int:99,int:30,int:40]"),
    )?;
    // Insertion order independence: (3, "c"), (1, "a"), (2, "b") prints canonically 1, 2, 3!
    assert_4way(
        "r3_ret_map",
        r#"main() -> Map(int, Utf8String) = Map((3, "c"), (1, "a")).set(2, "b").set(1, "A");"#,
        Some(r#"map:{int:1=>str:"A",int:2=>str:"b",int:3=>str:"c"}"#),
    )?;
    assert_4way(
        "r3_ret_set",
        "main() -> Set(int) = Set(30, 10, 20).insert(15).remove(20).union(Set(5, 30));\n",
        Some("set:{int:5,int:10,int:15,int:30}"),
    )?;
    assert_4way(
        "r3_ret_bytes",
        "main() -> Bytes = (Bytes(1, 2, 3) ++ Bytes(4, 5)).slice(1, 4);\n",
        Some("bytes:[2,3,4]"),
    )?;
    assert_4way(
        "r3_ret_range_slice",
        "main() -> Range(int) = (10..=20).slice(2, 6);\n",
        Some("range:12..<16"),
    )?;
    assert_4way(
        "r3_ret_range_open",
        "main() -> Range(int) = 42..;\n",
        Some("range:42.."),
    )?;
    assert_4way(
        "r3_ret_nested",
        r#"
main() -> (Map(Utf8String, [Set(int)]), Bytes, Range(int)) = {
    local m = Map(("b", [Set(3, 1)]), ("a", [Set(2, 4).inter(Set(4, 5))]));
    local b = Bytes(65, 66, 67).slice(0, 2);
    local r = 1..=3;
    (m, b, r)
};
"#,
        Some(
            r#"tuple:(map:{str:"a"=>array:[set:{int:4}],str:"b"=>array:[set:{int:1,int:3}]},bytes:[65,66],range:1..=3)"#,
        ),
    )?;
    Ok(())
}

#[test]
fn r3_collections_data_atoms_bubbling_and_tail_loop_4way_parity() -> TestRes {
    let atom_src = r#"
test_atoms(r_hi: Range(int[10..=20])) -> int = {
    local s: Set(#red | #blue) = Set(#red, #blue);
    local s2 = s.insert(#green).remove(#red);
    local in_s = if #blue in s2 && #red not in s2 && s2.contains(#green) { 1 } else { 0 };
    local s_hit = match s2[#blue] { #blue -> 10, _ -> 0 };

    local m: Map(#red | #blue, #ok | #err) = Map((#red, #ok), (#blue, #err));
    local m2 = m.set(#green, #ok).remove(#red);
    local in_m = if #green in m2 && #red not in m2 && m2.contains(#blue) { 1 } else { 0 };
    local m_hit = match m2[#green] { #ok -> 20, _ -> 0 };
    local m_get = match m2.get(#blue) { #err -> 30, _ -> 0 };

    local arr = [#red].push(#blue);
    local arr2 = arr.set(0, #green);
    local a_hit = match arr2[0] { #green -> 40, _ -> 0 };

    local r0 = r_hi[0] else #outOfBounds -> -1;
    local r_oob = (10..=20)[11] else #outOfBounds -> 5;
    local r_open = (100..)[5] else #outOfBounds -> 0;
    in_s + s_hit + in_m + m_hit + m_get + a_hit + r0 + r_oob + r_open
};

test_bubble(cond: bool) -> int = {
    local mv = if cond { Map((1, 10)) } else { #none };
    local sv = if cond { Set(1, 2) } else { #none };
    local bv = if cond { Bytes(1, 2) } else { #none };
    local av = if cond { [1, 2] } else { #none };
    local rv = if cond { 0..=4 } else { #none };
    local g1 = (mv[1] else #notFound -> 0) else #none -> 1;
    local g2 = (av.push(3)).len else #none -> 2;
    local g3 = (av ++ [4]).len else #none -> 3;
    local g4 = (bv ++ Bytes(3)).len else #none -> 4;
    local g5 = (sv.insert(3)).len else #none -> 5;
    local g6 = (rv.slice(0, 2)).len else #none -> 6;
    local g7 = (sv.union(sv)).len else #none -> 7;
    local g8 = (mv.set(2, 20).remove(1)).len else #none -> 8;
    g1 + g2 + g3 + g4 + g5 + g6 + g7 + g8
};

main() -> int = test_atoms(10..=20) + test_bubble(false) + test_bubble(true);
"#;
    // test_atoms = 222, test_bubble(false) = 1+2+3+4+5+6+7+8 = 36,
    // test_bubble(true) = 10 + 3 + 3 + 3 + 3 + 2 + 2 + 1 = 27; total = 285.
    assert_4way("r3_atoms_bubble", atom_src, Some("int:285"))?;

    // Tail-recursive persistent Vec + Map accumulation running 600 steps under stack_limit = 32!
    let tail_src = r#"
build_loop(n: int, v: [int], m: Map(int, int)) -> int =
    if n <= 0 {
        v.len + m.len + (v[599] else #outOfBounds -> 0) + (m[7] else #notFound -> 0)
    } else {
        local k = n mod 16;
        local v1 = v.push(n);
        local m1 = m.set(k, n);
        build_loop(n - 1, v1, m1)
    };

main() -> int = build_loop(600, [], Map());
"#;
    let tight_cfg = OracleConfig {
        stack_limit: 32,
        ..OracleConfig::default()
    };
    let rep = verify_differential("r3_tail_coll", tail_src, &tight_cfg)?;
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    // len(v)=600, len(m)=16, v[599]=1, m[7]=7 => 624
    assert_eq!(rep.aot_canonical, "int:624");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn r3_collections_value_codec_surface_and_roundtrip_coverage() -> TestRes {
    let mut rt = RtContext::default();
    let interner = Interner::new();

    // 1. Round-trip Bytes, Range (incl/excl/open), PVec, PMap, PSet through value_codec
    let bytes_v = Value::Bytes(vec![10, 20, 30]);
    let bw = kernel_to_word(&mut rt, &bytes_v)?;
    let br = bw.as_ref(&rt.heap)?;
    assert_eq!(word_to_kernel(&rt, br)?, bytes_v);
    assert_eq!(format_word_surface(&rt, br, &interner), "Bytes(10, 20, 30)");
    assert_eq!(format_word_canonical(&rt, br), "bytes:[10,20,30]");
    rt.heap.release(bw)?;

    for (rng_v, surf, canon) in [
        (
            Value::Range(IntRange::closed(Int::from(1), Int::from(5))),
            "1..=5",
            "range:1..=5",
        ),
        (
            Value::Range(IntRange::half_open(Int::from(2), Int::from(7))),
            "2..<7",
            "range:2..<7",
        ),
        (
            Value::Range(IntRange::open(Int::from(9))),
            "9..",
            "range:9..",
        ),
    ] {
        let rw = kernel_to_word(&mut rt, &rng_v)?;
        let rr = rw.as_ref(&rt.heap)?;
        assert_eq!(word_to_kernel(&rt, rr)?, rng_v);
        assert_eq!(format_word_surface(&rt, rr, &interner), surf);
        assert_eq!(format_word_canonical(&rt, rr), canon);
        rt.heap.release(rw)?;
    }

    let i4 = OwnedWord::int(4);
    let i5 = OwnedWord::int(5);
    let pv = rt.heap.alloc_pvec_owned(&[&i4, &i5])?;
    let pvr = pv.as_ref(&rt.heap)?;
    assert_eq!(format_word_surface(&rt, pvr, &interner), "[4, 5]");
    assert_eq!(
        word_to_kernel(&rt, pvr)?,
        Value::Tuple(vec![Value::Int(Int::from(4)), Value::Int(Int::from(5))])
    );
    rt.heap.release(pv)?;

    let i9 = OwnedWord::int(9);
    let i3 = OwnedWord::int(3);
    let ps = rt.heap.alloc_pset_owned(&[&i9, &i3])?;
    let psr = ps.as_ref(&rt.heap)?;
    assert_eq!(format_word_surface(&rt, psr, &interner), "Set(3, 9)");
    assert_eq!(format_word_canonical(&rt, psr), "set:{int:3,int:9}");
    let ps_k = word_to_kernel(&rt, psr)?;
    let ps_w = kernel_to_word(&mut rt, &ps_k)?;
    assert_eq!(
        format_word_surface(&rt, ps_w.as_ref(&rt.heap)?, &interner),
        "Map((3, 3), (9, 9))"
    );
    rt.heap.release(ps)?;
    rt.heap.release(ps_w)?;

    // 2. values_bit_identical distinguishes -0.0 vs +0.0 inside Value::Family
    let mut m_pos = BTreeMap::new();
    m_pos.insert(Value::Int(Int::from(1)), Value::F64(CanonF64::new(0.0)));
    let mut m_neg = BTreeMap::new();
    m_neg.insert(Value::Int(Int::from(1)), Value::F64(CanonF64::new(-0.0)));
    assert!(values_bit_identical(
        &Value::Family(m_pos.clone()),
        &Value::Family(m_pos.clone())
    ));
    assert!(!values_bit_identical(
        &Value::Family(m_pos),
        &Value::Family(m_neg)
    ));

    // 3. Error cleanup paths in kernel_to_word (oversized Range, Closure inside Family key/val)
    let huge = Int::from(i128::MAX);
    assert!(kernel_to_word(&mut rt, &Value::Range(IntRange::open(huge.clone()))).is_err());
    assert!(kernel_to_word(&mut rt, &Value::Range(IntRange::closed(Int::zero(), huge))).is_err());
    let clo = Value::Closure(Closure {
        params: Vec::new(),
        body: TermId(0),
        captures: BTreeMap::new(),
    });
    let mut bad_key = BTreeMap::new();
    bad_key.insert(Value::Int(Int::from(1)), Value::Str("ok".to_owned()));
    bad_key.insert(clo.clone(), Value::Int(Int::from(2)));
    assert!(kernel_to_word(&mut rt, &Value::Family(bad_key)).is_err());
    let mut bad_val = BTreeMap::new();
    bad_val.insert(Value::Str("k1".to_owned()), Value::Str("v1".to_owned()));
    bad_val.insert(Value::Str("k2".to_owned()), clo);
    assert!(kernel_to_word(&mut rt, &Value::Family(bad_val)).is_err());

    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn r3_display_literals_4way_parity_and_unused_binding_diag_bridge() -> TestRes {
    let display_src = r#"
empty_m() -> Map(Utf8String, int) = {};
empty_s() -> Set(int) = {};

main() -> int {
    local em = empty_m();
    local es = empty_s();
    local prices = { "apple" -> 3, "pear" -> 5, "plum" -> 2 };
    local allowed = { "apple", "plum" };
    local a = if "apple" in allowed { prices["apple"] else #notFound -> 0 } else { 0 };
    local b = if "pear" in { "pear", "plum" } { prices["pear"] else #notFound -> 0 } else { 0 };
    local c = if { x: 2 } == { x: 2 } { 10 } else { 0 };
    local d = em["none"] else #notFound -> 1;
    a + b + c + d + es.len + allowed.len
}
"#;
    // 3 + 5 + 10 + 1 + 0 + 2 = 21
    assert_4way("r3_display_literals", display_src, Some("int:21"))?;

    // Verify `E_RES_UNUSED_BINDING` and `E_SYN_*` bridge cleanly through `compile_source`.
    let unused_out = zed_driver::compile_source(
        "unused.zed",
        "main() -> int {\n  local dead = 1;\n  2\n}\n",
        zed_driver::CompileConfig::default(),
    )?;
    assert!(unused_out.has_errors());
    assert!(
        unused_out
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == "E_RES_UNUSED_BINDING"),
        "expected E_RES_UNUSED_BINDING, got {:?}",
        unused_out.diagnostics.as_slice()
    );

    for (code, src) in [
        (
            "E_SYN_BLOCK_IN_HEAD",
            "f() -> int = if { local x = 1; x > 0 } { 1 } else { 0 };\n",
        ),
        (
            "E_SYN_DISPLAY_IN_BODY",
            "f() -> int = if true { 1, 2 } else { 0 };\n",
        ),
        (
            "E_SYN_MIXED_DISPLAY",
            "f() -> int = { \"a\" -> 1, 2 }.len;\n",
        ),
    ] {
        let out = zed_driver::compile_source("syn.zed", src, zed_driver::CompileConfig::default())?;
        assert!(out.has_errors());
        assert!(
            out.diagnostics.as_slice().iter().any(|d| d.code == code),
            "expected {code} for `{src}`, got {:?}",
            out.diagnostics.as_slice()
        );
    }

    // Exercise `agent_query` + `agent_ast_walk` across `Expr::Display` (`Empty`/`Set`/`Map`) and UFCS.
    let q_src = r#"
struct Boxed { v: int }
Boxed.bump() -> int = this.v + 1;
helper() -> int = 7;
add_pair(a: int, b: int) -> int = a + b;

use_it(b: Boxed) -> int {
    local e = {};
    local s = { helper(), b.bump() };
    local m = { 1 -> helper(), 2 -> b.bump };
    local pv = match b { Boxed(v:) -> v };
    local inf = 1 ~add_pair~ 2;
    e.len + s.len + m.len + pv + inf
}
"#;
    let refs = zed_driver::query_source(
        "q.zed",
        q_src,
        &zed_driver::QueryMode::Refs("helper".to_owned()),
    )?;
    assert!(
        refs.hits.len() >= 2,
        "expected refs inside displays: {refs:?}"
    );
    let box_refs = zed_driver::query_source(
        "q.zed",
        q_src,
        &zed_driver::QueryMode::Refs("Boxed".to_owned()),
    )?;
    assert!(
        box_refs.hits.iter().any(|h| h.kind == "pat_ref"),
        "expected pat_ref hit for Boxed: {box_refs:?}"
    );
    let calls = zed_driver::query_source(
        "q.zed",
        q_src,
        &zed_driver::QueryMode::Calls("Boxed.bump".to_owned()),
    )?;
    assert!(
        calls.hits.len() >= 2,
        "expected UFCS calls inside displays: {calls:?}"
    );
    let helper_calls = zed_driver::query_source(
        "q.zed",
        q_src,
        &zed_driver::QueryMode::Calls("helper".to_owned()),
    )?;
    assert!(
        helper_calls.hits.len() >= 2,
        "expected helper calls inside displays: {helper_calls:?}"
    );
    let inf_calls = zed_driver::query_source(
        "q.zed",
        q_src,
        &zed_driver::QueryMode::Calls("add_pair".to_owned()),
    )?;
    assert!(
        inf_calls.hits.iter().any(|h| h.kind == "incoming_call"),
        "expected infix incoming_call: {inf_calls:?}"
    );
    // Fallback `resolution_matches_defs` on `Resolution::Ufcs` when `selected_call` is `None`.
    let ufcs_fallback_src = r#"
struct Boxed { v: int }
Boxed.bump() -> int = this.v + 1;
bad_call(b: Boxed) -> int = b.bump(999);
"#;
    let ufcs_refs = zed_driver::query_source(
        "q_fb.zed",
        ufcs_fallback_src,
        &zed_driver::QueryMode::Refs("Boxed.bump".to_owned()),
    )?;
    assert!(
        !ufcs_refs.hits.is_empty(),
        "expected UFCS fallback ref hit: {ufcs_refs:?}"
    );
    // Exercise non-matching Decl::Push and Stmt::Push port-query branches in `agent_query`.
    let port_src = "p_a <- 1;\nf(p_b: int) -> int {\n  p_b <- 2;\n  0\n}\n";
    let port_hits = zed_driver::query_source(
        "q_port.zed",
        port_src,
        &zed_driver::QueryMode::UsesPort("other_port".to_owned()),
    )?;
    assert!(port_hits.hits.is_empty());
    Ok(())
}
