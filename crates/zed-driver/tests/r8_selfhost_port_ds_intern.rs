//! End-to-end verification and bit-for-bit Rust-vs-Zed differential parity suite for
//! `zed/selfhost/{ds,intern}/**` (`crates/zed-ds` + `crates/zed-intern`, 33 pure-Zed files).

#![forbid(unsafe_code)]

use std::{
    collections::BTreeSet,
    error::Error,
    fmt::Write as _,
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicU64, Ordering},
};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, find_disallowed_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, compile_source_with_mode, compile_workspace_file, emit_aot_object,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics, run_jit,
    verify_differential_with_mode,
};
use zed_ds::{
    Arena, BitSet, DenseMap, DiGraph, DiGraphBuilder, Dominators, DsError, NodeId, UnionFind,
    bourdoncle_wto, bourdoncle_wto_all, radix_sort_by_u32, radix_sort_by_u64, tarjan_scc,
    topo_sort,
};
use zed_intern::{
    InternError, MatchKind, SpellingIndex, SpellingScope, StringInterner, Suggestion, SymId,
    SymMap, SymSet, matches_folded, osa_distance_le_one,
};
use zed_span::FileId;
use zed_syntax::format_source_canonical_with_mode;

type TestRes = Result<(), Box<dyn Error>>;
type GraphCase<'a> = (&'a str, usize, &'a [u32], u32);

const EXPECTED_SELFHOST_REL_PATHS: &str = "\
ds/arena.zed ds/bit_ops.zed ds/bitset.zed ds/dense_map.zed ds/dom.zed ds/dom_frontier.zed \
ds/dom_lt.zed ds/error.zed ds/graph.zed ds/id.zed ds/lib.zed ds/radix.zed ds/scc.zed \
ds/topo.zed ds/union_find.zed ds/wto.zed ds/wto_dfs.zed ds/wto_nest.zed \
intern/error.zed intern/interner.zed intern/lib.zed intern/rolling.zed intern/spelling.zed \
intern/spelling/avl.zed intern/spelling/buckets.zed intern/spelling/query.zed \
intern/spelling/query_scope.zed intern/spelling/rank.zed intern/spelling/scope.zed \
intern/sym_map.zed intern/sym_set.zed intern/unicode_case.zed intern/unicode_case_table.zed";

const ZED_FMT_HELPERS: &str = r#"
/// Formats bool.
fb(b: bool) -> Utf8String = if b then "true" else "false";
/// Formats int array.
fi(xs: [int]) -> Utf8String { "[" ++ loop i { initial .s = ""; while i < xs.len; s' = s ++ (if i > 0 then ", " else "") ++ int_to_str(xs[i] else _ -> 0); }.s ++ "]" }
/// Formats nested int arrays.
fii(xss: [[int]]) -> Utf8String { "[" ++ loop i { initial .s = ""; while i < xss.len; row: [int] = xss[i] else _ -> []; s' = s ++ (if i > 0 then ", " else "") ++ fi(row); }.s ++ "]" }
/// Formats optional int.
fopt(v: int | #none) -> Utf8String = match v { #none -> "None", x -> "Some(" ++ int_to_str(x) ++ ")" };
"#;

const ZED_DS_CONT_SRC: &str = r#"//! Differential parity driver for ds containers and radix sort.
import ds.arena.{arena_as_slice, arena_get, arena_is_empty, arena_len, arena_push, arena_set, arena_try_push, arena_with_capacity};
import ds.bitset.{bitset_clear, bitset_contains, bitset_count_ones, bitset_difference_with, bitset_insert, bitset_intersect_with, bitset_is_disjoint, bitset_is_empty, bitset_is_subset, bitset_new, bitset_ones_collect, bitset_remove, bitset_union_with, bitset_with_capacity};
import ds.dense_map.{dense_map_clear, dense_map_contains_key, dense_map_eq, dense_map_get, dense_map_get_or_insert_with, dense_map_insert, dense_map_is_empty, dense_map_keys, dense_map_len, dense_map_new, dense_map_remove, dense_map_values, dense_map_with_capacity};
import ds.error.{ds_error_capacity_overflow, ds_error_display, ds_error_node_out_of_bounds};
import ds.id.{int_to_str, node_id, node_id_display, node_id_from_index, u32_max};
import ds.radix.{radix_sort_pairs_u32, radix_sort_pairs_u64};
import ds.union_find.{uf_classes, uf_eq, uf_is_empty, uf_len, uf_make_set, uf_new, uf_same_set, uf_union, uf_union_changed, uf_with_len};
__HELPERS__
/// Formats pair array.
fpairs(ps: [(int, int)]) -> Utf8String { "[" ++ loop i { initial .acc = ""; while i < ps.len; (a, b) = ps[i] else _ -> (0, 0); acc' = acc ++ (if i > 0 then ", " else "") ++ "(" ++ int_to_str(a) ++ ", " ++ int_to_str(b) ++ ")"; }.acc ++ "]" }
/// Entry point.
main() -> Utf8String {
    id_ok = match node_id_from_index(42) { #none -> -1, n -> n.raw };
    id_ov = match node_id_from_index(u32_max() + 1) { #none -> -1, n -> n.raw };
    l_id = "id:" ++ node_id_display(node_id(7)) ++ ":" ++ int_to_str(id_ok) ++ ":" ++ int_to_str(id_ov);
    l_err = "err:" ++ ds_error_display(ds_error_capacity_overflow("arena")) ++ ";" ++ ds_error_display(ds_error_node_out_of_bounds(node_id(9), 4));
    a0 = arena_with_capacity(4); empty0 = arena_is_empty(a0);
    (a1, id0) = arena_push(a0, 100);
    (a2, id1) = match arena_try_push(a1, 200) { #capacityOverflow(_) -> (a1, u32_max()), #nodeOutOfBounds(_, _) -> (a1, u32_max()), pair -> pair };
    a3 = match arena_set(a2, id0, 105) { #none -> a2, next -> next };
    a4 = loop i { initial .ar = a3; while i < arena_len(ar); cur = arena_get(ar, i) else _ -> 0; ar' = match arena_set(ar, i, cur + 1) { #none -> ar, nxt -> nxt }; }.ar;
    sl = arena_as_slice(a4);
    sum_v = loop i { initial .s = 0; while i < sl.len; s' = s + (sl[i] else _ -> 0); }.s;
    l_arena = "arena:" ++ fb(empty0) ++ ":" ++ fb(arena_is_empty(a4)) ++ ":" ++ int_to_str(arena_len(a4)) ++ ":" ++ fopt(arena_get(a4, id0)) ++ ":" ++ fopt(arena_get(a4, id1)) ++ ":" ++ fi(sl) ++ ":" ++ int_to_str(sum_v);
    d0 = dense_map_with_capacity(8); dm_e0 = dense_map_is_empty(d0);
    (d1, _p0) = dense_map_insert(d0, 5, 50); (d2, _p1) = dense_map_insert(d1, 1, 10);
    (d3, prev5) = dense_map_insert(d2, 5, 55); (d3b, _p1b) = dense_map_insert(d3, 1, 11);
    (d4, _g1) = dense_map_get_or_insert_with(d3b, 3, () -> 30);
    (d5, _g2) = dense_map_get_or_insert_with(d4, 3, () -> 999);
    has3 = dense_map_contains_key(d5, 3); got3 = dense_map_get(d5, 3);
    (d6, rem5) = dense_map_remove(d5, 5);
    (q1, _x1) = dense_map_insert(dense_map_new(), 1, 11); (q2, _x2) = dense_map_insert(q1, 3, 30);
    (q3, _x3) = dense_map_insert(q2, 90, 1); (q4, _x4) = dense_map_remove(q3, 90);
    l_dm = "dm:" ++ fb(dm_e0) ++ ":" ++ int_to_str(dense_map_len(d6)) ++ ":" ++ fb(has3) ++ ":" ++ fopt(got3) ++ ":" ++ fopt(prev5) ++ ":" ++ fopt(rem5) ++ ":" ++ fi(dense_map_keys(d6)) ++ ":" ++ fi(dense_map_values(d6)) ++ ":" ++ fb(dense_map_eq(d6, q4)) ++ ":" ++ fb(dense_map_is_empty(dense_map_clear(q4)));
    ba = [0, 59, 60, 61, 63, 64, 119, 120, 191]; bs0 = bitset_with_capacity(200); bs_e0 = bitset_is_empty(bs0);
    bs_a0 = loop i { initial .bs = bs0; while i < ba.len; (b2, _f) = bitset_insert(bs, ba[i] else _ -> 0); bs' = b2; }.bs;
    (bs_a1, rem61) = bitset_remove(bs_a0, 61); (bs_a, _ins61) = bitset_insert(bs_a1, 61);
    bb = [60, 64, 120, 250];
    bs_b = loop i { initial .bs = bitset_new(); while i < bb.len; (b2, _f) = bitset_insert(bs, bb[i] else _ -> 0); bs' = b2; }.bs;
    (bs_u, uc) = bitset_union_with(bs_a, bs_b); (bs_i, ic) = bitset_intersect_with(bs_a, bs_b); (bs_d, dc) = bitset_difference_with(bs_a, bs_b);
    l_bs = "bs:" ++ fb(bs_e0) ++ ":" ++ fb(rem61) ++ ":" ++ fb(bitset_contains(bs_a, 60)) ++ ":" ++ fb(bitset_contains(bs_a, 62)) ++ ":" ++ fb(bitset_is_empty(bitset_clear(bs_a))) ++ ":" ++ int_to_str(bitset_count_ones(bs_a)) ++ ":" ++ fb(uc) ++ ":" ++ fb(ic) ++ ":" ++ fb(dc) ++ ":" ++ fb(bitset_is_subset(bs_i, bs_a)) ++ ":" ++ fb(bitset_is_disjoint(bs_d, bs_b)) ++ ":" ++ fi(bitset_ones_collect(bs_u)) ++ ":" ++ fi(bitset_ones_collect(bs_i)) ++ ":" ++ fi(bitset_ones_collect(bs_d));
    uf0 = uf_new(); uf0_e = uf_is_empty(uf0);
    (_uf0b, mk0) = match uf_make_set(uf0) { #capacityOverflow(_) -> (uf0, u32_max()), #nodeOutOfBounds(_, _) -> (uf0, u32_max()), p -> p };
    (u1, r01, c01) = uf_union_changed(uf_with_len(7), 0, 1); (u2, r23, c23) = uf_union_changed(u1, 2, 3);
    (u3, r13, c13) = uf_union_changed(u2, 1, 3); (u4, r03, c03) = uf_union_changed(u3, 0, 3);
    (u5, _r56) = uf_union(u4, 5, 6); (u5b, same03) = uf_same_set(u5, 0, 3); (u5c, same05) = uf_same_set(u5b, 0, 5);
    (v1, _v1) = uf_union(uf_with_len(7), 3, 0); (v2, _v2) = uf_union(v1, 2, 1); (v3, _v3) = uf_union(v2, 0, 2); (v4, _v4) = uf_union(v3, 6, 5);
    eq_uf = uf_eq(u5c, v4); (_u6, cls) = uf_classes(u5c);
    l_uf = "uf:" ++ fb(uf0_e) ++ ":" ++ int_to_str(mk0) ++ ":" ++ int_to_str(uf_len(u5c)) ++ ":" ++ fb(same03) ++ ":" ++ fb(same05) ++ ":(" ++ int_to_str(r01) ++ ", " ++ fb(c01) ++ "):(" ++ int_to_str(r23) ++ ", " ++ fb(c23) ++ "):(" ++ int_to_str(r13) ++ ", " ++ fb(c13) ++ "):(" ++ int_to_str(r03) ++ ", " ++ fb(c03) ++ "):" ++ fb(eq_uf) ++ ":" ++ fii(cls);
    p32 = radix_sort_pairs_u32([(70000, 1), (5, 2), (70000, 3), (0, 4), (u32_max(), 5), (5, 6)], (k: int, _v: int) -> k);
    p64 = radix_sort_pairs_u64([(shl(1, 61), 1), (42, 2), (shl(1, 61), 3), (shl(1, 33), 4), (0, 5)], (k: int, _v: int) -> k);
    l_id ++ "\n" ++ l_err ++ "\n" ++ l_arena ++ "\n" ++ l_dm ++ "\n" ++ l_bs ++ "\n" ++ l_uf ++ "\nr32:" ++ fpairs(p32) ++ "\nr64:" ++ fpairs(p64) ++ "\n"
}
"#;

const ZED_DS_GRAPHS_SRC: &str = r#"//! Differential parity driver for CSR DiGraph, TopoSort, Tarjan SCC, Dominators, and WTO.
import ds.dom.{dom_children, dom_compute, dom_dominates, dom_entry, dom_idom, dom_strictly_dominates, dom_tree};
import ds.dom_frontier.{dom_frontiers};
import ds.graph.{digraph_builder_add_node, digraph_builder_build, digraph_builder_new, digraph_builder_try_add_edge, digraph_builder_with_edge_capacity, digraph_edge_count, digraph_from_edges, digraph_node_count, digraph_out_degree, digraph_reverse};
import ds.id.{NodeId, int_to_str, node_id};
import ds.scc.{scc_component_id, scc_is_dag, tarjan_scc};
import ds.topo.{topo_sort};
import ds.wto.{WtoElem, bourdoncle_wto, bourdoncle_wto_all, wto_debug, wto_flatten_all, wto_head, wto_is_component};
__HELPERS__
/// Formats NodeId array.
fnodes(xs: [NodeId]) -> Utf8String { "[" ++ loop i { initial .a = ""; while i < xs.len; a' = a ++ (if i > 0 then ", " else "") ++ int_to_str((xs[i] else _ -> node_id(0)).raw); }.a ++ "]" }
/// Formats nested NodeId arrays.
fnl(xss: [[NodeId]]) -> Utf8String { "[" ++ loop i { initial .a = ""; while i < xss.len; r: [NodeId] = xss[i] else _ -> []; a' = a ++ (if i > 0 then ", " else "") ++ fnodes(r); }.a ++ "]" }
/// Formats bool array.
fbs(xs: [bool]) -> Utf8String { "[" ++ loop i { initial .a = ""; while i < xs.len; a' = a ++ (if i > 0 then ", " else "") ++ fb(xs[i] else _ -> false); }.a ++ "]" }
/// Formats WTO list.
fwto(ws: [WtoElem]) -> Utf8String = loop i { initial .s = ""; while i < ws.len; e = ws[i] else #outOfBounds -> #vertex(node_id(0)); s' = s ++ (if i > 0 then ";" else "") ++ wto_debug(e); }.s;
/// Formats WTO (head, is_component) metadata.
fwmeta(ws: [WtoElem]) -> Utf8String { "[" ++ loop i { initial .a = ""; while i < ws.len; e = ws[i] else #outOfBounds -> #vertex(node_id(0)); a' = a ++ (if i > 0 then ", " else "") ++ "(" ++ int_to_str(wto_head(e).raw) ++ ", " ++ fb(wto_is_component(e)) ++ ")"; }.a ++ "]" }
/// Runs all graph algorithms on one case.
report_graph(name: Utf8String, n: int, edges: [(int, int)], entry_raw: int) -> Utf8String {
    b0 = digraph_builder_with_edge_capacity(digraph_builder_new(), edges.len);
    b1 = loop i { initial .b = b0; while i < n; b' = match digraph_builder_add_node(b) { #capacityOverflow(_) -> b, #nodeOutOfBounds(_, _) -> b, (nb, _nid) -> nb }; }.b;
    g = digraph_builder_build(loop i { initial .b = b1; while i < edges.len; (u, v) = edges[i] else _ -> (0, 0); b' = match digraph_builder_try_add_edge(b, node_id(u), node_id(v)) { #capacityOverflow(_) -> b, #nodeOutOfBounds(_, _) -> b, nb -> nb }; }.b);
    entry = node_id(entry_raw);
    degs = loop u { initial .d: [int] = []; while u < n; d' = d.push(digraph_out_degree(g, node_id(u))); }.d;
    hdr = "G:" ++ name ++ ":V=" ++ int_to_str(digraph_node_count(g)) ++ ":E=" ++ int_to_str(digraph_edge_count(g)) ++ ":revE=" ++ int_to_str(digraph_edge_count(digraph_reverse(g))) ++ ":deg=" ++ fi(degs);
    lt = match topo_sort(g) { #ok(ord) -> "topo:ok:" ++ fnodes(ord), #cycle(cyc) -> "topo:cyc:" ++ fnodes(cyc) };
    scc = tarjan_scc(g);
    ls = "scc:dag=" ++ fb(scc_is_dag(scc, g)) ++ ":cid0=" ++ fopt(scc_component_id(scc, entry)) ++ ":comps=" ++ fnl(scc.components) ++ ":of=" ++ fi(scc.component_of);
    ld = match dom_compute(g, entry) {
        #capacityOverflow(_) -> "", #nodeOutOfBounds(_, _) -> "",
        dom -> {
            idoms = loop u { initial .o: [int] = []; while u < n; p = match dom_idom(dom, node_id(u)) { #none -> -1, q -> q.raw }; o' = o.push(p); }.o;
            doms = loop a { initial .o: [bool] = []; while a < n; o' = loop b { initial .acc = o; while b < n; acc' = acc.push(dom_dominates(dom, node_id(a), node_id(b))); }.acc; }.o;
            sdoms = loop a { initial .o: [bool] = []; while a < n; o' = loop b { initial .acc = o; while b < n; acc' = acc.push(dom_strictly_dominates(dom, node_id(a), node_id(b))); }.acc; }.o;
            wdf = dom_frontiers(dom, digraph_from_edges(n, [])).len;
            "dom:e=" ++ int_to_str(dom_entry(dom).raw) ++ ":ch0=" ++ fnodes(dom_children(dom, dom_entry(dom))) ++ ":idoms=" ++ fi(idoms) ++ ":treeE=" ++ int_to_str(digraph_edge_count(dom_tree(dom))) ++ ":df=" ++ fnl(dom_frontiers(dom, g)) ++ ":wdf=" ++ int_to_str(wdf) ++ ":doms=" ++ fbs(doms) ++ ":sdoms=" ++ fbs(sdoms)
        },
    };
    lw = match bourdoncle_wto(g, entry) { #capacityOverflow(_) -> "", #nodeOutOfBounds(_, _) -> "", ws -> "wto:meta=" ++ fwmeta(ws) ++ "|dbg=" ++ fwto(ws) ++ "|flat=" ++ fnodes(wto_flatten_all(ws)) };
    hdr ++ "\n" ++ lt ++ "\n" ++ ls ++ "\n" ++ ld ++ "\n" ++ lw ++ "\nwto_all:" ++ fwto(bourdoncle_wto_all(g)) ++ "\n"
}
/// Entry point.
main() -> Utf8String =
    report_graph("diamond", 4, [(0, 1), (0, 2), (1, 3), (2, 3)], 0)
        ++ report_graph("irreducible", 5, [(0, 1), (0, 2), (1, 2), (2, 1), (1, 3), (2, 3), (3, 4), (4, 0)], 0)
        ++ report_graph("nested_loops", 6, [(0, 1), (1, 2), (2, 3), (3, 2), (3, 4), (4, 1), (4, 5), (2, 4)], 0)
        ++ report_graph("self_and_disconn", 5, [(0, 0), (0, 1), (2, 3), (3, 4), (4, 2)], 0)
        ++ report_graph("tail_to_cycle", 5, [(0, 1), (1, 2), (2, 3), (3, 1), (0, 4)], 0);
"#;

const ZED_INTERN_SRC: &str = r#"//! Differential parity driver for zed-intern.
import ds.id.{int_to_str};
import intern.error.{intern_error_arena_overflow, intern_error_display, intern_error_symbol_table_full};
import intern.interner.{StringInterner, SymId, interner_byte_len, interner_get, interner_intern, interner_iter_len, interner_iter_new, interner_iter_next, interner_iter_next_back, interner_len, interner_new, interner_resolve_or_empty, sym_id};
import intern.rolling.{hash_folded, matches_folded, osa_distance_le_one, prefix_hash_full_hash, prefix_hash_new};
import intern.spelling.{SpellingIndex, spelling_index_from_interner, spelling_index_nearest_in_scope, spelling_index_remove, spelling_index_suggest, spelling_index_suggest_typos};
import intern.spelling.rank.{Suggestion};
import intern.spelling.scope.{spelling_scope_bind, spelling_scope_depth, spelling_scope_enter_scope, spelling_scope_exit_scope, spelling_scope_nearest, spelling_scope_new};
import intern.sym_map.{sym_map_eq, sym_map_get_or_insert_with, sym_map_insert, sym_map_keys, sym_map_new, sym_map_remove, sym_map_values};
import intern.sym_set.{sym_set_difference_with, sym_set_from_list, sym_set_insert, sym_set_intersect_with, sym_set_is_disjoint, sym_set_is_subset, sym_set_iter, sym_set_new, sym_set_union_with};
__HELPERS__
/// Formats SymId array.
fsyms(xs: [SymId]) -> Utf8String { "[" ++ loop i { initial .a = ""; while i < xs.len; a' = a ++ (if i > 0 then ", " else "") ++ int_to_str((xs[i] else _ -> sym_id(0)).raw); }.a ++ "]" }
/// Formats Suggestion.
fsugg(it: StringInterner, s: Suggestion) -> Utf8String { k = match s.kind { #exact -> "E", #oneEdit -> "O", #caseFolded -> "F" }; "(" ++ int_to_str(s.sym.raw) ++ ":" ++ interner_resolve_or_empty(it, s.sym) ++ ":" ++ int_to_str(s.distance) ++ ":" ++ k ++ ")" }
/// Formats optional Suggestion.
fos(it: StringInterner, s: Suggestion | #none) -> Utf8String = match s { #none -> "None", v -> fsugg(it, v) };
/// Formats query result line.
rq(idx: SpellingIndex, it: StringInterner, q: Utf8String, inc: bool, lim: int) -> Utf8String {
    res = if inc { spelling_index_suggest(idx, it, q, lim) } else { spelling_index_suggest_typos(idx, it, q, lim) };
    b = loop i { initial .s = ""; while i < res.len; su = res[i] else _ -> Suggestion(sym: sym_id(0), distance: 0, kind: #exact); s' = s ++ (if i > 0 then "," else "") ++ fsugg(it, su); }.s;
    "q:" ++ q ++ ":" ++ fb(inc) ++ ":[" ++ b ++ "]\n"
}
/// Entry point.
main() -> Utf8String {
    l_err = "err:" ++ intern_error_display(intern_error_symbol_table_full()) ++ ";" ++ intern_error_display(intern_error_arena_overflow(100, 50));
    words = ["format", "from", "count", "counter", "my_var", "café", "αβγ", "a", "", "mat", "hat", "cat", "bat", "aaa", "aaaa", "aaab", "__", "____", "xa", "xb", "xc", "xd", "xe", "xf", "xg", "xh", "xi", "xj", "xk", "xl", "xm", "xn", "xo", "xp", "xq", "xr", "xs", "xt"];
    it = loop i { initial .acc = interner_new(); while i < words.len; (a1, _id) = interner_intern(acc, words[i] else _ -> ""); acc' = a1; }.acc;
    l_it = "it:len=" ++ int_to_str(interner_len(it)) ++ ":bytes=" ++ int_to_str(interner_byte_len(it));
    (i1, f0) = interner_iter_next(interner_iter_new(it)); (i2, b0) = interner_iter_next_back(i1);
    f0s = match f0 { #none -> "None", (s, t) -> "Some(\"" ++ int_to_str(s.raw) ++ ":" ++ t ++ "\")" };
    b0s = match b0 { #none -> "None", (s, t) -> "Some(\"" ++ int_to_str(s.raw) ++ ":" ++ t ++ "\")" };
    l_de = "it_de:" ++ f0s ++ ":" ++ b0s ++ ":rem=" ++ int_to_str(interner_iter_len(i2));
    (m1, _p1) = sym_map_insert(sym_map_new(), sym_id(4), 40); (m2, _p2) = sym_map_insert(m1, sym_id(1), 10); (m3, _v2) = sym_map_get_or_insert_with(m2, sym_id(2), () -> 20);
    (s1, _a1) = sym_map_insert(sym_map_new(), sym_id(1), 10); (s2, _a2) = sym_map_insert(s1, sym_id(2), 20); (s3, _a3) = sym_map_insert(s2, sym_id(4), 40); (s4, _a4) = sym_map_insert(s3, sym_id(200), 9); (s5, _a5) = sym_map_remove(s4, sym_id(200));
    l_sm = "sm:" ++ fsyms(sym_map_keys(m3)) ++ ":" ++ fi(sym_map_values(m3)) ++ ":eq=" ++ fb(sym_map_eq(m3, s5));
    sa = sym_set_from_list([sym_id(1), sym_id(64), sym_id(130)]); sb = sym_set_from_list([sym_id(64), sym_id(65), sym_id(200)]);
    su = sym_set_union_with(sa, sb); si = sym_set_intersect_with(sb, sa); sd = sym_set_difference_with(sa, sb);
    l_ss = "ss:u=" ++ fsyms(sym_set_iter(su)) ++ ":i=" ++ fsyms(sym_set_iter(si)) ++ ":d=" ++ fsyms(sym_set_iter(sd)) ++ ":sub=" ++ fb(sym_set_is_subset(si, sa)) ++ ":disj=" ++ fb(sym_set_is_disjoint(sd, sb));
    i_dot = from_codepoint(304) ++ "d"; i_comb = "i" ++ from_codepoint(775) ++ "d";
    l_osa = "osa:" ++ fopt(osa_distance_le_one("form", "from")) ++ ":" ++ fopt(osa_distance_le_one("café", "cafe")) ++ ":" ++ fopt(osa_distance_le_one("αβγ", "αγβ")) ++ ":" ++ fopt(osa_distance_le_one("abcd", "badc")) ++ ":" ++ fb(matches_folded("myVar", "my_var")) ++ ":" ++ fb(matches_folded("HTTP_Status", "httpstatus")) ++ ":" ++ fb(matches_folded(i_dot, i_comb));
    (hn, hh) = hash_folded("ǍB"); (dn, dh) = hash_folded(from_codepoint(304) ++ "_X"); l_uc = "uc:" ++ fb(matches_folded("Ạ", "ạ")) ++ ":" ++ fb(matches_folded(from_codepoint(8490), "k")) ++ ":" ++ fb(matches_folded("Ǎb", "ǎb")) ++ ":" ++ fb(matches_folded(from_codepoint(1154), from_codepoint(1155))) ++ ":hash=" ++ int_to_str(hn) ++ "," ++ int_to_str(hh) ++ ":" ++ int_to_str(dn) ++ "," ++ int_to_str(dh) ++ ":full=" ++ int_to_str(prefix_hash_full_hash(prefix_hash_new("ab")));
    idx = spelling_index_from_interner(it);
    qs = rq(idx, it, "count", true, 5) ++ rq(idx, it, "form", true, 5) ++ rq(idx, it, "cont", true, 5) ++ rq(idx, it, "countx", true, 5) ++ rq(idx, it, "formet", true, 5) ++ rq(idx, it, "myVar", true, 5) ++ rq(idx, it, "cafe", true, 5) ++ rq(idx, it, "αγβ", true, 5) ++ rq(idx, it, "", false, 5) ++ rq(idx, it, "rat", true, 10) ++ rq(idx, it, "aaaa", false, 5) ++ rq(idx, it, "____", false, 5) ++ rq(idx, it, "x", true, 3);
    sc_cat = match interner_get(it, "cat") { #none -> sym_id(0), s -> s };
    sc_bat = match interner_get(it, "bat") { #none -> sym_id(0), s -> s };
    (v1, _va) = sym_set_insert(sym_set_new(), sc_cat); (v2, _vb) = sym_set_insert(v1, sc_bat);
    scoped = fos(it, spelling_index_nearest_in_scope(idx, it, "rat", v2));
    (idx_rem, rem_bat) = spelling_index_remove(idx, it, sc_bat);
    after_rem = fos(it, spelling_index_nearest_in_scope(idx_rem, it, "rat", v2));
    (idx_x1, _rxj) = spelling_index_remove(idx_rem, it, match interner_get(it, "xj") { #none -> sym_id(0), s -> s });
    (idx_x2, _rxq) = spelling_index_remove(idx_x1, it, match interner_get(it, "xq") { #none -> sym_id(0), s -> s });
    after_x = rq(idx_x2, it, "x", true, 20);
    sc0 = spelling_scope_enter_scope(spelling_scope_new()); (sc1, _b1) = spelling_scope_bind(sc0, it, sc_cat);
    sc2 = spelling_scope_enter_scope(sc1); (sc3, _b2) = spelling_scope_bind(sc2, it, sc_bat);
    in_inner = fos(it, spelling_scope_nearest(sc3, it, "rat"));
    (sc4, _ex) = spelling_scope_exit_scope(sc3, it);
    after_exit = fos(it, spelling_scope_nearest(sc4, it, "rat"));
    l_err ++ "\n" ++ l_it ++ "\n" ++ l_de ++ "\n" ++ l_sm ++ "\n" ++ l_ss ++ "\n" ++ l_osa ++ ":" ++ l_uc ++ "\n" ++ qs ++ "scope:" ++ scoped ++ "|rem=" ++ fb(rem_bat) ++ ":" ++ after_rem ++ "|" ++ in_inner ++ "|" ++ after_exit ++ "|depth=" ++ int_to_str(spelling_scope_depth(sc4)) ++ "\n" ++ after_x
}
"#;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempWs {
    dir: PathBuf,
}

impl TempWs {
    fn stage(tag: &str, entry_src: &str) -> Result<(Self, PathBuf), Box<dyn Error>> {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r8-sh-ds-intern-{tag}-{}-{seq}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
        let root = repo_root();
        copy_tree(&root.join("zed/selfhost/ds"), &dir.join("ds"))?;
        copy_tree(&root.join("zed/selfhost/intern"), &dir.join("intern"))?;
        let entry = dir.join("entry.zed");
        fs::write(&entry, entry_src)?;
        Ok((Self { dir }, entry))
    }
}

impl Drop for TempWs {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn repo_root() -> PathBuf {
    let base = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    base.canonicalize().unwrap_or(base)
}

fn copy_tree(src: &Path, dst: &Path) -> TestRes {
    fs::create_dir_all(dst)?;
    for ent in fs::read_dir(src)? {
        let ent = ent?;
        let (path, target) = (ent.path(), dst.join(ent.file_name()));
        if path.is_dir() {
            copy_tree(&path, &target)?;
        } else {
            fs::copy(&path, &target)?;
        }
    }
    Ok(())
}

fn collect_zed_files(dir: &Path, root: &Path, out: &mut BTreeSet<String>) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let path = ent?.path();
        if path.is_dir() {
            collect_zed_files(&path, root, out)?;
        } else if path.extension().and_then(|e| e.to_str()) == Some("zed") {
            let rel = path.strip_prefix(root)?.to_string_lossy();
            out.insert(rel.replace('\\', "/"));
        }
    }
    Ok(())
}

fn dot_pkg_cfg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_and_run_jit(tag: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let (_guard, entry) = TempWs::stage(tag, entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: load failed:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "{tag}: compile diags:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(out.live_objects, 0, "{tag}: leaked RtHeap objects");
    Ok(out.canonical)
}

fn unquote_canonical_str(canon: &str) -> Result<String, Box<dyn Error>> {
    let inner = canon
        .strip_prefix("str:\"")
        .and_then(|s| s.strip_suffix('"'))
        .ok_or_else(|| format!("expected canonical str, got `{canon}`"))?;
    let mut out = String::with_capacity(inner.len());
    let mut chars = inner.chars();
    while let Some(c) = chars.next() {
        if c == '\\' {
            match chars.next() {
                Some('n') => out.push('\n'),
                Some('t') => out.push('\t'),
                Some('"') => out.push('"'),
                Some('\\') => out.push('\\'),
                Some(o) => {
                    out.push('\\');
                    out.push(o);
                }
                None => out.push('\\'),
            }
        } else {
            out.push(c);
        }
    }
    Ok(out)
}

fn first_diff_line(a: &str, b: &str) -> String {
    for (idx, (la, lb)) in a.lines().zip(b.lines()).enumerate() {
        if la != lb {
            return format!("line {}:\n  have: {la:?}\n  want: {lb:?}", idx + 1);
        }
    }
    format!("line count {} vs {}", a.lines().count(), b.lines().count())
}

fn check_single_zed_file(rel: &str, idx: usize) -> TestRes {
    let src = fs::read_to_string(repo_root().join(rel))?;
    assert!(src.lines().count() <= 500, "{rel}: > 500 LOC");
    assert!(src.starts_with("//! "), "{rel}: missing `//!` header");
    for (i, line) in src.lines().enumerate() {
        assert!(line.chars().count() <= 110, "{rel}:{}: > 110 cols", i + 1);
    }
    let (hp, rp) = (concat!("/", "home/"), concat!("Rus", "sian doll"));
    for banned in ["TODO", "FIXME", "positional", hp, rp] {
        assert!(!src.contains(banned), "{rel}: forbidden `{banned}`");
    }
    let fid = FileId(u32::try_from(idx).unwrap_or(u32::MAX));
    let fmt = format_source_canonical_with_mode(fid, &src, SyntaxMode::DotAssign)?;
    let d = first_diff_line(&src, &fmt.formatted);
    assert!(!fmt.changed, "{rel}: CanonFmt drift ({d})");
    let fmt2 = format_source_canonical_with_mode(fid, &fmt.formatted, SyntaxMode::DotAssign)?;
    assert!(!fmt2.changed, "{rel}: CanonFmt not idempotent");
    Ok(())
}

#[test]
fn all_33_ported_zed_files_parse_canonfmt_zero_drift_hygiene_and_typecheck_dot_assign() -> TestRes {
    let root = repo_root();
    let expected: BTreeSet<String> = EXPECTED_SELFHOST_REL_PATHS
        .split_whitespace()
        .map(|s| format!("zed/selfhost/{s}"))
        .collect();
    let mut discovered = BTreeSet::new();
    collect_zed_files(&root.join("zed/selfhost/ds"), &root, &mut discovered)?;
    collect_zed_files(&root.join("zed/selfhost/intern"), &root, &mut discovered)?;
    assert_eq!(discovered, expected, "ported file inventory mismatch");

    for (idx, rel) in expected.iter().enumerate() {
        check_single_zed_file(rel, idx)?;
    }
    let entry_src = concat!(
        "//! Workspace compilation probe for all ported ds and intern modules.\n\n",
        "import ds.lib.{ds_self_smoke};\nimport intern.lib.{intern_self_smoke};\n\n",
        "/// Entry point verifying both libraries link and check cleanly.\n",
        "main() -> (int, int) = (ds_self_smoke(), intern_self_smoke());\n",
    );
    let (_guard, entry) = TempWs::stage("ws_check", entry_src)?;
    let cw = compile_workspace_file(&entry, dot_pkg_cfg())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "workspace diags:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(cw.unit_count(), 34);
    Ok(())
}

fn rust_ds_arena_dm_digest(out: &mut String) {
    let ok = NodeId::from_index(42).map_or(-1, |n| i64::from(n.0));
    let ov = NodeId::from_index(usize::MAX).map_or(-1, |n| i64::from(n.0));
    let _ = writeln!(out, "id:{}:{ok}:{ov}", NodeId(7));
    let e0 = DsError::CapacityOverflow { what: "arena" };
    let e1 = DsError::NodeOutOfBounds {
        node: NodeId(9),
        node_count: 4,
    };
    let _ = writeln!(out, "err:{e0};{e1}");
    let mut arena: Arena<NodeId, i64> = Arena::with_capacity(4);
    let e_init = arena.is_empty();
    let id0 = arena.push(100);
    let id1 = arena.try_push(200).ok().unwrap_or(NodeId(u32::MAX));
    if let Some(slot) = arena.get_mut(id0) {
        *slot = 105;
    }
    for (_, val) in arena.iter_enumerated_mut() {
        *val += 1;
    }
    let sum_v: i64 = arena.values().sum();
    let _ = writeln!(
        out,
        "arena:{e_init}:{}:{}:{:?}:{:?}:{:?}:{sum_v}",
        arena.is_empty(),
        arena.len(),
        arena.get(id0),
        arena.get(id1),
        arena.as_slice()
    );
    let mut dm: DenseMap<u32, i64> = DenseMap::with_capacity(8);
    let dm_e0 = dm.is_empty();
    let _ = dm.insert(5, 50);
    let _ = dm.insert(1, 10);
    let prev5 = dm.insert(5, 55);
    if let Some(v) = dm.get_mut(1) {
        *v = 11;
    }
    let _ = dm.get_or_insert_with(3, || 30);
    let _ = dm.get_or_insert_with(3, || 999);
    for (_, v) in dm.iter_mut() {
        *v += 0;
    }
    let (has3, got3, rem5) = (dm.contains_key(3), dm.get(3).copied(), dm.remove(5));
    let mut dm2 = DenseMap::new();
    for (k, v) in [(1, 11), (3, 30), (90, 1)] {
        let _ = dm2.insert(k, v);
    }
    let _ = dm2.remove(90);
    let mut dm_clr = dm2.clone();
    dm_clr.clear();
    let ks: Vec<_> = dm.keys().collect();
    let vs: Vec<_> = dm.values().copied().collect();
    let _ = writeln!(
        out,
        "dm:{dm_e0}:{}:{has3}:{got3:?}:{prev5:?}:{rem5:?}:{ks:?}:{vs:?}:{}:{}",
        dm.len(),
        dm == dm2,
        dm_clr.is_empty()
    );
}

fn rust_ds_bitset_digest(out: &mut String) {
    let mut bs_a = BitSet::with_capacity(200);
    let e0 = bs_a.is_empty();
    for b in [0usize, 59, 60, 61, 63, 64, 119, 120, 191] {
        let _ = bs_a.insert(b);
    }
    let rem61 = bs_a.remove(61);
    let _ = bs_a.insert(61);
    let mut bs_b = BitSet::new();
    for b in [60usize, 64, 120, 250] {
        let _ = bs_b.insert(b);
    }
    let (mut bs_u, mut bs_i, mut bs_d) = (bs_a.clone(), bs_a.clone(), bs_a.clone());
    let (uc, ic, dc) = (
        bs_u.union_with(&bs_b),
        bs_i.intersect_with(&bs_b),
        bs_d.difference_with(&bs_b),
    );
    let mut bs_clr = bs_a.clone();
    bs_clr.clear();
    let (ou, oi, od): (Vec<_>, Vec<_>, Vec<_>) = (
        bs_u.ones().collect(),
        bs_i.ones().collect(),
        bs_d.ones().collect(),
    );
    let _ = writeln!(
        out,
        "bs:{e0}:{rem61}:{}:{}:{}:{}:{uc}:{ic}:{dc}:{}:{}:{ou:?}:{oi:?}:{od:?}",
        bs_a.contains(60),
        bs_a.contains(62),
        bs_clr.is_empty(),
        bs_a.count_ones(),
        bs_i.is_subset(&bs_a),
        bs_d.is_disjoint(&bs_b)
    );
}

fn rust_ds_uf_radix_digest(out: &mut String) {
    let mut uf0 = UnionFind::new();
    let (uf0_e, mk0) = (uf0.is_empty(), uf0.make_set().ok().unwrap_or(u32::MAX));
    let mut uf1 = UnionFind::with_len(7);
    let m01 = uf1.union_changed(0, 1);
    let m23 = uf1.union_changed(2, 3);
    let m13 = uf1.union_changed(1, 3);
    let m03 = uf1.union_changed(0, 3);
    let _ = uf1.union(5, 6);
    let (s03, s05) = (uf1.same_set(0, 3), uf1.same_set(0, 5));
    let mut uf2 = UnionFind::with_len(7);
    for (a, b) in [(3, 0), (2, 1), (0, 2), (6, 5)] {
        let _ = uf2.union(a, b);
    }
    let _ = writeln!(
        out,
        "uf:{uf0_e}:{mk0}:{}:{s03}:{s05}:{m01:?}:{m23:?}:{m13:?}:{m03:?}:{}:{:?}",
        uf1.len(),
        uf1 == uf2,
        uf1.classes()
    );
    let mut p32: Vec<(u32, i64)> = vec![
        (70_000, 1),
        (5, 2),
        (70_000, 3),
        (0, 4),
        (u32::MAX, 5),
        (5, 6),
    ];
    radix_sort_by_u32(&mut p32, |&(k, _)| k);
    let mut p64: Vec<(u64, i64)> = vec![
        (1u64 << 61, 1),
        (42, 2),
        (1u64 << 61, 3),
        (1u64 << 33, 4),
        (0, 5),
    ];
    radix_sort_by_u64(&mut p64, |&(k, _)| k);
    let _ = writeln!(out, "r32:{p32:?}\nr64:{p64:?}");
}

#[test]
fn differential_parity_zed_ds_containers_and_radix() -> TestRes {
    let mut rust_out = String::new();
    rust_ds_arena_dm_digest(&mut rust_out);
    rust_ds_bitset_digest(&mut rust_out);
    rust_ds_uf_radix_digest(&mut rust_out);
    let body = ZED_DS_CONT_SRC.replace("__HELPERS__", ZED_FMT_HELPERS);
    let zed_out = unquote_canonical_str(&link_and_run_jit("ds_containers", &body)?)?;
    assert_eq!(
        zed_out, rust_out,
        "Rust vs Zed ds containers/radix mismatch"
    );
    Ok(())
}

fn format_dom_report_rust(out: &mut String, g: &DiGraph, entry: NodeId) {
    let Ok(dom) = Dominators::compute(g, entry) else {
        return;
    };
    let d = &dom;
    let idoms: Vec<_> = g
        .nodes()
        .map(|u| d.idom(u).map_or(-1, |p| i64::from(p.0)))
        .collect();
    let dfs: Vec<Vec<_>> = d
        .dom_frontiers(g)
        .into_iter()
        .map(|r| r.into_iter().map(|n| n.0).collect())
        .collect();
    let ch0: Vec<_> = d.dom_children(d.entry()).iter().map(|n| n.0).collect();
    let doms: Vec<_> = g
        .nodes()
        .flat_map(|a| g.nodes().map(move |b| d.dominates(a, b)))
        .collect();
    let sdoms: Vec<_> = g
        .nodes()
        .flat_map(|a| g.nodes().map(move |b| d.strictly_dominates(a, b)))
        .collect();
    let wdf = d
        .dom_frontiers(&DiGraph::from_edges(g.node_count(), &[]))
        .len();
    let _ = writeln!(
        out,
        "dom:e={}:ch0={ch0:?}:idoms={idoms:?}:treeE={}:df={dfs:?}:wdf={wdf}:doms={doms:?}:sdoms={sdoms:?}",
        d.entry().0,
        d.dom_tree().edge_count()
    );
}

fn format_graph_report_rust(name: &str, g: &DiGraph, entry: NodeId) -> String {
    let mut out = String::new();
    let rev_e = g.reverse().edge_count();
    let degs: Vec<_> = g.nodes().map(|u| g.out_degree(u)).collect();
    let _ = writeln!(
        out,
        "G:{name}:V={}:E={}:revE={rev_e}:deg={degs:?}",
        g.node_count(),
        g.edge_count()
    );
    match topo_sort(g) {
        Ok(ord) => {
            let ids: Vec<_> = ord.iter().map(|n| n.0).collect();
            let _ = writeln!(out, "topo:ok:{ids:?}");
        }
        Err(cyc) => {
            let ids: Vec<_> = cyc.iter().map(|n| n.0).collect();
            let _ = writeln!(out, "topo:cyc:{ids:?}");
        }
    }
    let scc = tarjan_scc(g);
    let comps: Vec<Vec<_>> = scc
        .components
        .iter()
        .map(|c| c.iter().map(|n| n.0).collect())
        .collect();
    let _ = writeln!(
        out,
        "scc:dag={}:cid0={:?}:comps={comps:?}:of={:?}",
        scc.is_dag(g),
        scc.component_id(entry),
        scc.component_of
    );
    format_dom_report_rust(&mut out, g, entry);
    if let Ok(wto) = bourdoncle_wto(g, entry) {
        let dbg: Vec<_> = wto.iter().map(|e| format!("{e:?}")).collect();
        let meta: Vec<_> = wto.iter().map(|e| (e.head().0, e.is_component())).collect();
        let mut flat = Vec::new();
        for e in &wto {
            e.flatten_into(&mut flat);
        }
        let fids: Vec<_> = flat.iter().map(|n| n.0).collect();
        let _ = writeln!(out, "wto:meta={meta:?}|dbg={}|flat={fids:?}", dbg.join(";"));
    }
    let all: Vec<_> = bourdoncle_wto_all(g)
        .iter()
        .map(|e| format!("{e:?}"))
        .collect();
    let _ = writeln!(out, "wto_all:{}", all.join(";"));
    out
}

#[test]
fn differential_parity_zed_ds_graphs_topo_scc_dom_wto() -> TestRes {
    let cases: [GraphCase<'_>; 5] = [
        ("diamond", 4, &[0, 1, 0, 2, 1, 3, 2, 3], 0),
        (
            "irreducible",
            5,
            &[0, 1, 0, 2, 1, 2, 2, 1, 1, 3, 2, 3, 3, 4, 4, 0],
            0,
        ),
        (
            "nested_loops",
            6,
            &[0, 1, 1, 2, 2, 3, 3, 2, 3, 4, 4, 1, 4, 5, 2, 4],
            0,
        ),
        ("self_and_disconn", 5, &[0, 0, 0, 1, 2, 3, 3, 4, 4, 2], 0),
        ("tail_to_cycle", 5, &[0, 1, 1, 2, 2, 3, 3, 1, 0, 4], 0),
    ];
    let mut rust_out = String::new();
    for (idx, (name, n, raw_edges, entry)) in cases.into_iter().enumerate() {
        let mut b = if idx == 0 {
            DiGraphBuilder::with_nodes(n).with_edge_capacity(raw_edges.len() / 2)
        } else {
            let mut b0 = DiGraphBuilder::new().with_edge_capacity(raw_edges.len() / 2);
            for _ in 0..n {
                let _ = b0.add_node()?;
            }
            b0
        };
        for &[src, dst] in raw_edges.as_chunks::<2>().0 {
            b.try_add_edge(NodeId(src), NodeId(dst))?;
        }
        rust_out.push_str(&format_graph_report_rust(name, &b.build(), NodeId(entry)));
    }
    let body = ZED_DS_GRAPHS_SRC.replace("__HELPERS__", ZED_FMT_HELPERS);
    let zed_out = unquote_canonical_str(&link_and_run_jit("ds_graphs", &body)?)?;
    assert_eq!(zed_out, rust_out, "Rust vs Zed graph algorithms mismatch");
    Ok(())
}

fn fmt_rust_sugg(it: &StringInterner, s: Suggestion) -> String {
    let k = match s.kind {
        MatchKind::Exact => "E",
        MatchKind::OneEdit => "O",
        MatchKind::CaseFolded => "F",
    };
    format!(
        "({}:{}:{}:{})",
        s.sym.raw(),
        it.resolve_or_empty(s.sym),
        s.distance,
        k
    )
}

fn rust_intern_tables_digest(out: &mut String, it: &StringInterner) {
    let ov = InternError::ArenaOverflow {
        current_bytes: 100,
        added_bytes: 50,
    };
    let _ = writeln!(out, "err:{};{ov}", InternError::SymbolTableFull);
    let _ = writeln!(out, "it:len={}:bytes={}", it.len(), it.byte_len());
    let mut it_iter = it.iter();
    let f0 = it_iter.next().map(|(s, t)| format!("{}:{t}", s.raw()));
    let b0 = it_iter.next_back().map(|(s, t)| format!("{}:{t}", s.raw()));
    let _ = writeln!(out, "it_de:{f0:?}:{b0:?}:rem={}", it_iter.len());
    let mut sm: SymMap<i64> = SymMap::new();
    let _ = sm.insert(SymId(4), 40);
    let _ = sm.insert(SymId(1), 10);
    let _ = sm.get_or_insert_with(SymId(2), || 20);
    let mut sm2: SymMap<i64> = SymMap::new();
    for (k, v) in [(1, 10), (2, 20), (4, 40), (200, 9)] {
        let _ = sm2.insert(SymId(k), v);
    }
    let _ = sm2.remove(SymId(200));
    let sk: Vec<_> = sm.keys().map(SymId::raw).collect();
    let sv: Vec<_> = sm.values().copied().collect();
    let _ = writeln!(out, "sm:{sk:?}:{sv:?}:eq={}", sm == sm2);
    let sa: SymSet = [SymId(1), SymId(64), SymId(130)].into_iter().collect();
    let sb: SymSet = [SymId(64), SymId(65), SymId(200)].into_iter().collect();
    let (mut su, mut si, mut sd) = (sa.clone(), sb.clone(), sa.clone());
    su.union_with(&sb);
    si.intersect_with(&sa);
    sd.difference_with(&sb);
    let (uu, ii, dd): (Vec<_>, Vec<_>, Vec<_>) = (
        su.iter().map(SymId::raw).collect(),
        si.iter().map(SymId::raw).collect(),
        sd.iter().map(SymId::raw).collect(),
    );
    let _ = writeln!(
        out,
        "ss:u={uu:?}:i={ii:?}:d={dd:?}:sub={}:disj={}",
        si.is_subset(&sa),
        sd.is_disjoint(&sb)
    );
    let ((hn, hh), (dn, dh)) = (ref_hash_folded("ǍB"), ref_hash_folded("\u{0130}_X"));
    let _ = writeln!(
        out,
        "osa:{:?}:{:?}:{:?}:{:?}:{}:{}:{}:uc:{}:{}:{}:{}:hash={hn},{hh}:{dn},{dh}:full={}",
        osa_distance_le_one("form", "from"),
        osa_distance_le_one("café", "cafe"),
        osa_distance_le_one("αβγ", "αγβ"),
        osa_distance_le_one("abcd", "badc"),
        matches_folded("myVar", "my_var"),
        matches_folded("HTTP_Status", "httpstatus"),
        matches_folded("\u{0130}d", "i\u{0307}d"),
        matches_folded("Ạ", "ạ"),
        matches_folded("\u{212A}", "k"),
        matches_folded("Ǎb", "ǎb"),
        matches_folded("\u{0482}", "\u{0483}"),
        // `"ab"` has no `_` or uppercase, so its folded hash equals its raw prefix hash.
        ref_hash_folded("ab").1
    );
}

/// Rust reference for the crate-private `hash_folded` in `crates/zed-intern/src/rolling.rs`.
fn ref_hash_folded(text: &str) -> (u32, u64) {
    let (mut n, mut h, base, m) = (0, 0u128, 0x0003_a7f5_9c2b_4d13, (1u128 << 61) - 1);
    let kept = text.chars().filter(|&c| c != '_');
    for c in kept.flat_map(char::to_lowercase) {
        (n, h) = (n + 1, (h * base + u128::from(c) + 1) % m);
    }
    (n, u64::try_from(h).unwrap_or(u64::MAX))
}

fn rust_intern_spelling_digest(out: &mut String, it: &StringInterner) {
    let mut idx = SpellingIndex::from_interner(it);
    let queries = [
        ("count", true, 5usize),
        ("form", true, 5),
        ("cont", true, 5),
        ("countx", true, 5),
        ("formet", true, 5),
        ("myVar", true, 5),
        ("cafe", true, 5),
        ("αγβ", true, 5),
        ("", false, 5),
        ("rat", true, 10),
        ("aaaa", false, 5),
        ("____", false, 5),
        ("x", true, 3),
    ];
    for (q, inc, lim) in queries {
        let res = if inc {
            idx.suggest(it, q, lim)
        } else {
            idx.suggest_typos(it, q, lim)
        };
        let parts: Vec<_> = res.into_iter().map(|s| fmt_rust_sugg(it, s)).collect();
        let _ = writeln!(out, "q:{q}:{inc}:[{}]", parts.join(","));
    }
    let opt = |s: Option<Suggestion>| s.map_or_else(|| "None".to_owned(), |v| fmt_rust_sugg(it, v));
    let sym_cat = it.get("cat").unwrap_or(SymId(0));
    let sym_bat = it.get("bat").unwrap_or(SymId(0));
    let vis: SymSet = [sym_cat, sym_bat].into_iter().collect();
    let scoped = opt(idx.nearest_in_scope(it, "rat", &vis));
    let rem_bat = idx.remove(it, sym_bat);
    let after_rem = opt(idx.nearest_in_scope(it, "rat", &vis));
    let mut sc = SpellingScope::new();
    sc.enter_scope();
    let _ = sc.bind(it, sym_cat);
    sc.enter_scope();
    let _ = sc.bind(it, sym_bat);
    let in_inner = opt(sc.nearest(it, "rat"));
    let _ = sc.exit_scope(it);
    let after_exit = opt(sc.nearest(it, "rat"));
    let _ = writeln!(
        out,
        "scope:{scoped}|rem={rem_bat}:{after_rem}|{in_inner}|{after_exit}|depth={}",
        sc.scope_depth()
    );
    // Remove two interior members of the 20-symbol `x?` buckets so the AVL two-child removal path runs.
    let _ = idx.remove(it, it.get("xj").unwrap_or(SymId(0)));
    let _ = idx.remove(it, it.get("xq").unwrap_or(SymId(0)));
    let parts: Vec<_> = idx
        .suggest(it, "x", 20)
        .into_iter()
        .map(|s| fmt_rust_sugg(it, s))
        .collect();
    let _ = writeln!(out, "q:x:true:[{}]", parts.join(","));
}

#[test]
fn differential_parity_zed_intern_tables_rolling_and_spelling() -> TestRes {
    let mut it = StringInterner::new();
    let words = [
        "format", "from", "count", "counter", "my_var", "café", "αβγ", "a", "", "mat", "hat",
        "cat", "bat", "aaa", "aaaa", "aaab", "__", "____", "xa", "xb", "xc", "xd", "xe", "xf",
        "xg", "xh", "xi", "xj", "xk", "xl", "xm", "xn", "xo", "xp", "xq", "xr", "xs", "xt",
    ];
    for w in words {
        let _ = it.intern(w);
    }
    let mut rust_out = String::new();
    rust_intern_tables_digest(&mut rust_out, &it);
    rust_intern_spelling_digest(&mut rust_out, &it);
    let body = ZED_INTERN_SRC.replace("__HELPERS__", ZED_FMT_HELPERS);
    let zed_out = unquote_canonical_str(&link_and_run_jit("intern_parity", &body)?)?;
    assert_eq!(zed_out, rust_out, "Rust vs Zed intern/spelling mismatch");
    Ok(())
}

#[test]
fn differential_parity_unicode_lowercase_every_scalar() -> TestRes {
    let mut rust_out = String::new();
    for c in char::MIN..=char::MAX {
        let lc: Vec<char> = c.to_lowercase().collect();
        assert!(lc.len() == 1 || c == '\u{0130}', "{c:?}: new multi-scalar");
        if lc.len() == 1 && lc[0] != c {
            let _ = writeln!(rust_out, "{}:{}", u32::from(c), u32::from(lc[0]));
        }
    }
    let src = r#"//! Exhaustive `char::to_lowercase` parity driver over every Unicode scalar.
import ds.id.{int_to_str}; import intern.unicode_case.{lowercase_with}; import intern.unicode_case_table.{unicode_lower_runs};
/// Entry point listing every scalar (surrogates skipped) whose single-scalar lowercase is not itself.
main() -> Utf8String { runs = unicode_lower_runs(); loop cp { initial .s = ""; while cp < 1114112; l = if cp >= 55296 && cp < 57344 then cp else lowercase_with(runs, cp); if l != cp { s' = s ++ int_to_str(cp) ++ ":" ++ int_to_str(l) ++ "\n"; }; }.s }
"#;
    let zed_out = unquote_canonical_str(&link_and_run_jit("uc_all", src)?)?;
    assert_eq!(zed_out, rust_out, "Rust vs Zed char::to_lowercase mismatch");
    Ok(())
}

fn verify_four_way_subsystem(tag: &str, entry_src: &str, want: &str) -> TestRes {
    let (_guard, entry) = TempWs::stage(tag, entry_src)?;
    let loaded = load_workspace_from_file(&entry, &dot_pkg_cfg())?;
    assert!(
        !loaded.has_errors(),
        "{tag}: load failed:\n{}",
        render_diagnostics(
            loaded.diagnostics.as_slice(),
            &loaded.sources,
            DiagFormat::Plain
        )
    );
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, want, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, want, "{tag}: pre-PE JIT mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, want,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, want, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF >= 1 MB"
    );

    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    assert_eq!(jit_out.canonical, want);

    let dummy = std::env::temp_dir().join(format!("zed-r8-sh-{tag}-aot-obj"));
    let obj = emit_aot_object(&unit, &BuildConfig::new(&dummy))?;
    let bad_syms = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        bad_syms.is_empty(),
        "{tag}: disallowed compiler symbols: {bad_syms:?}"
    );
    eprintln!(
        "[4way] {tag}: aot_bytes={} (< {MAX_STANDALONE_AOT_BYTES}), bad_syms=0, live_objects=0",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn four_way_aot_elf_parity_and_hygiene_ds_and_intern() -> TestRes {
    let ds_cont = r#"//! 4-way AOT parity for ds containers, bitset, union-find, and radix sort.
import ds.arena.{arena_get, arena_new, arena_push, checked_arena_next_id};
import ds.bitset.{bitset_count_ones, bitset_has_any_in_range, bitset_insert, bitset_with_capacity};
import ds.dense_map.{dense_map_get, dense_map_insert, dense_map_new};
import ds.id.{u32_max};
import ds.radix.{radix_sort_by_u32, radix_sort_by_u64};
import ds.union_find.{checked_uf_next_id, uf_same_set, uf_union, uf_with_len};
/// Entry point exercising ds containers, range probes, sentinel guards, and radix sort.
main() -> (int, int, int, int) {
    (ar, id0) = arena_push(arena_new(), 42); v = arena_get(ar, id0) else _ -> 0;
    (dm, _p) = dense_map_insert(dense_map_new(), 3, 99); dv = dense_map_get(dm, 3) else _ -> 0;
    (bs, _f) = bitset_insert(bitset_with_capacity(128), 64);
    has = if bitset_has_any_in_range(bs, 60, 65) && bitset_has_any_in_range(bs, 0, 64) && !bitset_has_any_in_range(bs, 0, 63) then 1 else 0;
    (uf, _r) = uf_union(uf_with_len(4), 0, 2); (_uf2, same) = uf_same_set(uf, 0, 2);
    guard_ok = match checked_arena_next_id(u32_max()) { #capacityOverflow(_) -> true, #nodeOutOfBounds(_, _) -> false, _ -> false }
        && match checked_uf_next_id(u32_max()) { #capacityOverflow(_) -> true, #nodeOutOfBounds(_, _) -> false, _ -> false };
    s32 = radix_sort_by_u32([30, 10, 20], x -> x); s64 = radix_sort_by_u64([300, 100, 200], x -> x);
    (v + dv, bitset_count_ones(bs) + has, if same && guard_ok then 1 else 0, (s32[0] else _ -> 0) + (s64[0] else _ -> 0))
}
"#;
    verify_four_way_subsystem(
        "ds_containers_4way",
        ds_cont,
        "tuple:(int:141,int:2,int:1,int:110)",
    )?;

    let ds_topo_scc = r#"//! 4-way AOT parity for ds CSR DiGraph, TopoSort, and Tarjan SCC.
import ds.graph.{digraph_from_edges}; import ds.id.{node_id}; import ds.scc.{tarjan_scc};
import ds.topo.{topo_sort};
/// Entry point exercising ds TopoSort and Tarjan SCC.
main() -> (int, int) {
    g = digraph_from_edges(5, [(node_id(0), node_id(1)), (node_id(1), node_id(2)), (node_id(2), node_id(1)), (node_id(2), node_id(3)), (node_id(3), node_id(4)), (node_id(0), node_id(3))]);
    cyc = match topo_sort(g) { #ok(_) -> 0, #cycle(c) -> c.len };
    scc = tarjan_scc(g);
    (cyc, scc.components.len)
}
"#;
    verify_four_way_subsystem(
        "ds_graphs_topo_scc_4way",
        ds_topo_scc,
        "tuple:(int:3,int:4)",
    )?;

    let ds_dom_wto = r#"//! 4-way AOT parity for ds Dominators, Dominance Frontiers, and Bourdoncle WTO.
import ds.dom.{dom_compute, dom_dominates}; import ds.dom_frontier.{dom_frontiers};
import ds.graph.{digraph_from_edges}; import ds.id.{node_id};
import ds.wto.{bourdoncle_wto, wto_flatten_all};
/// Entry point exercising ds Dominators, Dominance Frontiers, and WTO.
main() -> (int, int) {
    g = digraph_from_edges(5, [(node_id(0), node_id(1)), (node_id(1), node_id(2)), (node_id(2), node_id(1)), (node_id(2), node_id(3)), (node_id(3), node_id(4)), (node_id(0), node_id(3))]);
    dom_ok = match dom_compute(g, node_id(0)) { #capacityOverflow(_) -> 0, #nodeOutOfBounds(_, _) -> 0, d -> if dom_dominates(d, node_id(0), node_id(4)) && dom_frontiers(d, g).len == 5 then 1 else 0 };
    wto_len = match bourdoncle_wto(g, node_id(0)) { #capacityOverflow(_) -> 0, #nodeOutOfBounds(_, _) -> 0, ws -> wto_flatten_all(ws).len };
    (dom_ok, wto_len)
}
"#;
    verify_four_way_subsystem("ds_graphs_dom_wto_4way", ds_dom_wto, "tuple:(int:1,int:5)")?;

    let intern_src = r#"//! 4-way AOT parity for full zed-intern including SymSpell SpellingIndex and SpellingScope.
import intern.interner.{interner_intern, interner_new}; import intern.lib.{intern_self_smoke};
import intern.rolling.{prefix_hash_full_hash, prefix_hash_new};
import intern.spelling.{spelling_index_from_interner, spelling_index_inject_bucket_key, spelling_index_suggest};
import intern.spelling.buckets.{checked_node_budget, spelling_key_exact};
/// Entry point exercising zed-intern, node-budget boundaries, and collision-decoy rejection.
main() -> (int, int, int) {
    s_in = intern_self_smoke();
    bud = if checked_node_budget(4294967285, 0, 4, true) && !checked_node_budget(4294967286, 0, 4, true) && checked_node_budget(4294967286, 1, 4, true) then 1 else 0;
    (it1, _sa) = interner_intern(interner_new(), "alpha"); (it2, s_decoy) = interner_intern(it1, "zzzzz");
    idx1 = spelling_index_inject_bucket_key(spelling_index_from_interner(it2), it2, spelling_key_exact(5, prefix_hash_full_hash(prefix_hash_new("alpha"))), s_decoy);
    decoy_ok = if spelling_index_suggest(idx1, it2, "alpha", 5).len == 1 then 1 else 0;
    (s_in, bud, decoy_ok)
}
"#;
    verify_four_way_subsystem("intern_4way", intern_src, "tuple:(int:1,int:1,int:1)")?;
    Ok(())
}
