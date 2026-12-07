//! End-to-end verification and 4-way differential parity tests for the
//! self-hosted Layer-0 Zed compiler modules (`R8-01/zed-l0`):
//! - `zed/compiler/span.zed` (`FileId`, `Span`, `LineIndex`, `SourceMap`)
//! - `zed/compiler/ds.zed` (`Arena`, `BitSet`, `UnionFind`, CSR `DiGraph`,
//!   Kahn `topoSort`, iterative Tarjan SCC, Bourdoncle WTO, dominators, radix sort)
//! - `zed/compiler/num.zed` (exact unbounded `Int`/`Rat`, `gcd`/`lcm`/`crt`, IEEE `totalOrder`)
//! - `zed/compiler/diag.zed` (`DiagDoc`, `Repair`, `O(K)` `FixPlan`, renderers)
//! - `zed/compiler/intern.zed` (`StringInterner`, `SymMap`/`SymSet`, SymSpell d1/d2)
//! - `zed/compiler/hash.zed` (spec-exact BLAKE3-256, framed digests, `DetHash`, `SplitMix64`)
//!
//! Verifies every module parses cleanly, passes `zed-check` under default uniform
//! 4-form blocks (`CheckConfig::default()`), executes with 4-way differential
//! parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`), and links together in a multi-unit
//! workspace.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, find_disallowed_symbols};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, compile_source, compile_workspace_file, emit_aot_object, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential,
};
use zed_hash::{Hasher as RustHasher, SplitMix64, fnv1a_64};

type TestRes = Result<(), Box<dyn Error>>;

const SPAN_SRC: &str = include_str!("../../../zed/compiler/span.zed");
const DS_SRC: &str = include_str!("../../../zed/compiler/ds.zed");
const NUM_SRC: &str = include_str!("../../../zed/compiler/num.zed");
const DIAG_SRC: &str = include_str!("../../../zed/compiler/diag.zed");
const INTERN_SRC: &str = include_str!("../../../zed/compiler/intern.zed");
const HASH_SRC: &str = include_str!("../../../zed/compiler/hash.zed");

static WS_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir {
    dir: PathBuf,
}

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = WS_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed-r8-l0-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self { dir })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.dir);
    }
}

fn with_main(module_src: &str, main_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDir::new("entry")?;
    fs::write(tmp.dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let mut out = String::with_capacity(module_src.len() + main_src.len() + 2);
    out.push_str(module_src);
    out.push('\n');
    out.push_str(main_src);
    let entry = tmp.dir.join("entry.zed");
    fs::write(&entry, &out)?;
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load failed:\n{}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    Ok(link_workspace_to_source(&ws))
}

fn assert_4way_and_aot_hygiene(tag: &str, src: &str, expected: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, expected,
        "{tag}: pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE JIT mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    eprintln!(
        "[r8_zed_l0] {tag}: 4-way PASS ({expected}), stripped AOT ELF = {} B (< {MAX_STANDALONE_AOT_BYTES})",
        rep.aot_size_bytes
    );

    let unit = compile_source(&format!("{tag}.zed"), src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "{tag}: compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "{tag}: JIT leaked heap objects");
    assert_eq!(jit_out.canonical, expected, "{tag}: run_jit mismatch");

    let dummy_path = std::env::temp_dir().join(format!("zed-r8-l0-obj-{tag}"));
    let obj = emit_aot_object(&unit, &BuildConfig::new(&dummy_path))?;
    let disallowed = find_disallowed_symbols(&obj.bytes, COMPILER_SYMBOL_DENYLIST)?;
    assert!(
        disallowed.is_empty(),
        "{tag}: disallowed compiler symbols in AOT object: {disallowed:?}"
    );
    Ok(())
}

#[test]
fn all_six_l0_modules_parse_and_check_cleanly_under_default_uniform_blocks() -> TestRes {
    let modules = [
        ("zed/compiler/span.zed", SPAN_SRC),
        ("zed/compiler/ds.zed", DS_SRC),
        ("zed/compiler/num.zed", NUM_SRC),
        ("zed/compiler/diag.zed", DIAG_SRC),
        ("zed/compiler/intern.zed", INTERN_SRC),
        ("zed/compiler/hash.zed", HASH_SRC),
    ];
    for (name, src) in modules {
        let probe = with_main(src, "main() -> int = 1;\n")?;
        let unit = compile_source(name, &probe, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "{name}: check failed under CheckConfig::default():\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        assert_eq!(
            unit.diagnostics.warning_count(),
            0,
            "{name}: unexpected warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn span_l0_4way_differential_parity_and_utf8_line_index() -> TestRes {
    let main = r#"
main() -> int = {
    // "ab\ncé\n😀z" -> bytes:
    // line 1: [97, 98, 10] (0..3)
    // line 2: [99, 195, 169, 10] (3..7), 'é' at 4..6
    // line 3: [240, 159, 152, 128, 122] (7..12), 'z' at 11
    local src = [97, 98, 10, 99, 195, 169, 10, 240, 159, 152, 128, 122];
    local sm0 = source_map_new();
    local add1 = source_map_add(sm0, "lexer.zed", src);
    local sm1 = add1[0];
    local f0 = add1[1];

    local lc_a = source_map_line_col(sm1, f0, byte_pos(0)) else #outOfBounds -> LineCol(line: 0, col: 0);
    local lc_e = source_map_line_col(sm1, f0, byte_pos(4)) else #outOfBounds -> LineCol(line: 0, col: 0);
    local lc_z = source_map_line_col(sm1, f0, byte_pos(11)) else #outOfBounds -> LineCol(line: 0, col: 0);

    local sp1 = span_new(f0, 3, 6);
    local sp2 = span_new(f0, 4, 11);
    local sp_other = span_new(file_id(9), 0, 2);
    local merged = span_merge(sp1, sp2);
    local merged_cross = span_merge(sp1, sp_other);
    local slice_bs = source_map_span_bytes(sm1, sp1) else #outOfBounds -> [];
    local lr = line_index_line_range((source_map_get(sm1, f0) else #outOfBounds -> SourceFile(id: f0, name: "", content: [], lines: line_index_build([]))).lines, src, 1);

    local v_ok = match utf8_validate_u8(src) { #ok -> true, _ -> false };
    local v_overlong = match utf8_validate_u8([97, 192, 128]) { #badUtf8(at) -> at == 1, _ -> false };
    local v_surrogate = match utf8_validate_u8([237, 160, 128]) { #badUtf8(at) -> at == 0, _ -> false };
    local v_oob_byte = match utf8_validate_u8([195, 384]) { #badUtf8(at) -> at == 0, _ -> false };
    local fl = utf8_floor_boundary(src, 9);
    local ce = utf8_ceil_boundary(src, 9);
    local norm = normalize_newlines_u8([97, 13, 10, 98, 13, 99]);

    local ok = lc_a.line == 1
        && lc_a.col == 1
        && lc_e.line == 2
        && lc_e.col == 2
        && lc_z.line == 3
        && lc_z.col == 2
        && span_overlaps(sp1, sp2)
        && span_len(merged) == 8
        && byte_pos_raw(merged_cross.start) == 3
        && byte_pos_raw(merged_cross.end) == 6
        && is_lt(span_cmp(sp1, sp2))
        && span_contains_pos(sp1, 4)
        && !span_contains_pos(sp1, 6)
        && slice_bs.len == 3
        && lr[0] == 3
        && lr[1] == 6
        && v_ok
        && v_overlong
        && v_surrogate
        && v_oob_byte
        && fl == 7
        && ce == 11
        && norm.len == 5;
    if ok { 101 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_span", &with_main(SPAN_SRC, main)?, "int:101")
}

#[test]
fn ds_l0_containers_and_signed_radix_4way_parity() -> TestRes {
    let main = r#"
local at_i(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> -1;

main() -> int = {
    // 1. Flat IntArena + StrArena
    local a0 = int_arena_new();
    local p1 = int_arena_push(a0, 40);
    local p2 = int_arena_push(p1[0], 2);
    local a2 = int_arena_set(p2[0], p1[1], 400) else #outOfBounds -> p2[0];
    local av = (int_arena_get(a2, p1[1]) else #outOfBounds -> 0)
        + (int_arena_get(a2, p2[1]) else #outOfBounds -> 0);
    local oob_ok = match int_arena_get(a2, arena_id(99)) { #outOfBounds -> true, _ -> false };
    local sa = str_arena_push(str_arena_new(), "ok");
    local str_ok = (str_arena_get(sa[0], sa[1]) else #outOfBounds -> "") == "ok";

    // 2. 60-bit word-packed BitSet across multiple words (bits 3, 59, 60, 125)
    local b1 = bitset_set(bitset_set(bitset_set(bitset_new(130), 3), 59), 60);
    local b2 = bitset_set(bitset_set(bitset_new(130), 60), 125);
    local bu = bitset_union(b1, b2);
    local bi = bitset_inter(b1, b2);
    local bd = bitset_diff(b1, b2);
    local ones = bitset_ones(bu);
    local bs_ok = bitset_count(bu) == 4
        && bitset_count(bi) == 1
        && bitset_count(bd) == 2
        && bitset_test(bu, 59)
        && bitset_test(bu, 60)
        && bitset_test(bu, 125)
        && !bitset_test(bd, 60)
        && ones.len == 4
        && at_i(ones, 2) == 60;

    // 3. Path-compressed Union-Find
    local uf0 = uf_new(6);
    local u1 = uf_union(uf0, 0, 1);
    local u2 = uf_union(u1[0], 1, 2);
    local u3 = uf_union(u2[0], 3, 4);
    local uf_ok = uf_connected(u3[0], 0, 2)
        && !uf_connected(u3[0], 2, 3)
        && uf_components(u3[0]) == 3;

    // 4. Stable 8-bit LSD radix sort: unsigned multi-byte AND signed negative keys + stability
    local rs = radix_sort_pairs([1024, 5, 255, 5, 0, 65537, 256], [10, 20, 30, 40, 50, 60, 70]);
    local sk = rs[0];
    local sv = rs[1];
    local srs = radix_sort_pairs([-5, 2, -1, 0, -5], [1, 2, 3, 4, 5]);
    local ssk = srs[0];
    local ssv = srs[1];
    local radix_ok = sk.len == 7
        && at_i(sk, 0) == 0 && at_i(sk, 1) == 5 && at_i(sk, 2) == 5
        && at_i(sv, 1) == 20 && at_i(sv, 2) == 40 && at_i(sk, 6) == 65537
        && ssk.len == 5
        && at_i(ssk, 0) == -5 && at_i(ssk, 1) == -5 && at_i(ssk, 2) == -1
        && at_i(ssk, 3) == 0 && at_i(ssk, 4) == 2
        && at_i(ssv, 0) == 1 && at_i(ssv, 1) == 5 && at_i(ssv, 2) == 3
        && at_i(ssv, 3) == 4 && at_i(ssv, 4) == 2;

    if av == 402 && oob_ok && str_ok && bs_ok && uf_ok && radix_ok { 202 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_ds_ctr", &with_main(DS_SRC, main)?, "int:202")
}

#[test]
fn ds_l0_graphs_tarjan_wto_dominators_4way_parity() -> TestRes {
    let main = r#"
local at_i(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> -1;
local wto_code(xs: [WtoElem], i: int) -> int = match xs[i] else #outOfBounds -> #vertex(id: -1) {
    #vertex(id) -> id,
    #openComp(head) -> 100 + head,
    #closeComp(head) -> 200 + head,
};

main() -> int = {
    // 1. CSR DiGraph + Kahn topoSort (acyclic & cyclic)
    local dag = digraph_from_edges(5, [0, 0, 1, 2, 3], [2, 1, 3, 3, 4]);
    local topo_ok = match topoSort(dag) {
        #acyclic(ord) -> ord.len == 5
            && at_i(ord, 0) == 0 && at_i(ord, 1) == 1 && at_i(ord, 2) == 2
            && at_i(ord, 3) == 3 && at_i(ord, 4) == 4,
        #cyclic(_) -> false,
    };

    // 2. Tarjan SCC + exact-tag Bourdoncle WTO on 0 -> 1 -> 2 -> 1, 2 -> 3 -> 3
    local cyc = digraph_from_edges(4, [0, 1, 2, 2, 3], [1, 2, 1, 3, 3]);
    local cyc_topo_ok = match topoSort(cyc) { #cyclic(rem) -> rem.len == 3, #acyclic(_) -> false };
    local scc = tarjan_scc(cyc);
    local scc_ok = scc.comp_count == 3
        && at_i(scc.comp_of, 1) == at_i(scc.comp_of, 2)
        && at_i(scc.comp_of, 0) != at_i(scc.comp_of, 1);
    local wto = bourdoncle_wto(cyc, 0);
    // Exact expected sequence: vertex(0), openComp(1), vertex(2), closeComp(1), openComp(3), closeComp(3)
    local wto_ok = wto.len == 6
        && wto_code(wto, 0) == 0
        && wto_code(wto, 1) == 101
        && wto_code(wto, 2) == 2
        && wto_code(wto, 3) == 201
        && wto_code(wto, 4) == 103
        && wto_code(wto, 5) == 203;

    // 3. Dominators & duplicate-free DF on multi-path join + entry loop + entry self-loop + no-pred entry
    local cfg = digraph_from_edges(7, [0, 0, 1, 1, 3, 4, 2, 5], [1, 2, 3, 4, 5, 5, 5, 6]);
    local dom = compute_dominators(cfg, 0);
    local df1 = dom_frontier(dom, 1);
    local df_ent_none = dom_frontier(dom, 0);
    local dom_loop = compute_dominators(digraph_from_edges(2, [0, 1], [1, 0]), 0);
    local df_loop0 = dom_frontier(dom_loop, 0);
    local dom_self = compute_dominators(digraph_from_edges(1, [0], [0]), 0);
    local df_self0 = dom_frontier(dom_self, 0);
    local dom_ok = dominates(dom, 0, 6)
        && dominates(dom, 5, 6)
        && dominates(dom, 1, 3)
        && !dominates(dom, 1, 5)
        && !dominates(dom, 2, 5)
        && at_i(dom.idom, 5) == 0
        && df1.len == 1 && at_i(df1, 0) == 5
        && df_ent_none.len == 0
        && df_loop0.len == 1 && at_i(df_loop0, 0) == 0
        && df_self0.len == 1 && at_i(df_self0, 0) == 0;

    if topo_ok && cyc_topo_ok && scc_ok && wto_ok && dom_ok { 203 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_ds_graph", &with_main(DS_SRC, main)?, "int:203")
}

#[test]
fn num_l0_4way_differential_parity_int_rat_crt_total_order() -> TestRes {
    let main = r#"
main() -> int = {
    // 1. Exact unbounded BigInt arithmetic (exceeds i64::MAX!)
    local big_a = shl(1, 80) * 6;
    local big_b = shl(1, 80) * 9;
    local big_g = gcd_canon(big_a, big_b);
    local big_l = lcm_canon(big_a, big_b);
    local big_ok = big_g == shl(1, 80) * 3 && big_l == shl(1, 80) * 18;

    // 2. Floor/ceil division, egcd Bezout identity, mod_inv, CRT (ok + incompatible), pow_mod
    local fd = floor_div(-7, 3) else #divByZero -> 0;
    local cd = ceil_div(-7, 3) else #divByZero -> 0;
    local eg = egcd(240, 46);
    local inv = mod_inv(3, 11) else #noInverse -> -1;
    local no_inv = match mod_inv(6, 9) { #noInverse -> true, _ -> false };
    local c_ok = crt(2, 3, 3, 5) else #incompatibleModuli -> CrtResult(rem: -1, modulus: 0);
    local c_bad = match crt(1, 6, 2, 9) { #incompatibleModuli -> true, _ -> false };
    local pm = pow_mod(3, 13, 1000) else #divByZero -> -1 else #negativeExponent -> -2;
    local pm_neg = match pow_mod(3, -1, 7) { #negativeExponent -> true, _ -> false };

    // 3. Exact canonical Rat arithmetic + #divByZero
    local r1 = rat_new(4, -6) else #divByZero -> rat_zero();
    local r2 = rat_new(5, 6) else #divByZero -> rat_zero();
    local rsum = rat_add(r1, r2);
    local rprod = rat_mul(r1, r2);
    local rdiv_zero = match rat_div(r1, rat_zero()) { #divByZero -> true, _ -> false };

    // 4. IntInterval join & meet
    local ivm = iv_meet(iv_range(2, 10), iv_range(5, 20));
    local iv_ok = iv_contains(ivm, 7) && !iv_contains(ivm, 3);

    // 5. IEEE 754 totalOrder: -inf < -1.0 < -0.0 < +0.0 < 1.0 < +inf < NaN
    local pos_inf = 1.0 / 0.0;
    local neg_inf = -1.0 / 0.0;
    local qnan = 0.0 / 0.0;
    local neg_zero = -0.0;
    local pos_zero = 0.0;
    local to_ok = f64_is_neg_zero(neg_zero)
        && !f64_is_neg_zero(pos_zero)
        && is_lt(f64_total_cmp(neg_inf, -1.0))
        && is_lt(f64_total_cmp(-1.0, neg_zero))
        && is_lt(f64_total_cmp(neg_zero, pos_zero))
        && is_lt(f64_total_cmp(pos_zero, 1.0))
        && is_lt(f64_total_cmp(1.0, pos_inf))
        && is_lt(f64_total_cmp(pos_inf, qnan))
        && f64_total_eq(qnan, qnan)
        && f64_approx_eq(int_to_f64(42), 42.0, 1e-12);

    local ok = big_ok
        && fd == -3
        && cd == -2
        && eg.g == 2
        && 240 * eg.x + 46 * eg.y == 2
        && inv == 4
        && no_inv
        && c_ok.rem == 8
        && c_ok.modulus == 15
        && c_bad
        && pm == 323
        && pm_neg
        && r1.num == -2
        && r1.den == 3
        && rsum.num == 1
        && rsum.den == 6
        && rprod.num == -5
        && rprod.den == 9
        && rdiv_zero
        && iv_ok
        && to_ok;
    if ok { 303 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_num", &with_main(NUM_SRC, main)?, "int:303")
}

#[test]
fn diag_l0_4way_differential_parity_repairs_fixplan_render() -> TestRes {
    let main = r#"
main() -> int = {
    local sp1 = diag_span(0, 10, 15);
    local sp2 = diag_span(0, 12, 18); // overlaps sp1!
    local sp3 = diag_span(0, 20, 24); // disjoint!
    local sp4 = diag_span(0, 30, 34); // behaviorChanging!
    local sp_ins = diag_span(0, 5, 5); // zero-length point insertion conflict check!

    local d1 = DiagDoc(
        code: "E_TYPE",
        severity: #error,
        title: "type mismatch",
        primary_span: sp1,
        labels: [DiagLabel(span: sp1, message: "expected int", primary: true)],
        notes: ["add explicit conversion"],
        repairs: [Repair(title: "replace with 0", safety: #machineSafe, edits: [TextEdit(span: sp1, replacement: "0")])],
    );
    local d2 = DiagDoc(
        code: "W_OVERLAP",
        severity: #warning,
        title: "overlapping suggestion",
        primary_span: sp2,
        labels: [],
        notes: [],
        repairs: [Repair(title: "overlap edit", safety: #machineSafe, edits: [TextEdit(span: sp2, replacement: "1")])],
    );
    local d3 = DiagDoc(
        code: "R_OPT",
        severity: #remark,
        title: "fused loop",
        primary_span: sp3,
        labels: [],
        notes: [],
        repairs: [Repair(title: "annotate total", safety: #machineSafe, edits: [TextEdit(span: sp3, replacement: "@total ")])],
    );
    local d4 = DiagDoc(
        code: "W_API",
        severity: #warning,
        title: "behavior edit",
        primary_span: sp4,
        labels: [],
        notes: [],
        repairs: [Repair(title: "change mode", safety: #behaviorChanging, edits: [TextEdit(span: sp4, replacement: "x")])],
    );

    local d5a = DiagDoc(
        code: "W_INS1",
        severity: #warning,
        title: "ins1",
        primary_span: sp_ins,
        labels: [],
        notes: [],
        repairs: [Repair(title: "ins a", safety: #machineSafe, edits: [TextEdit(span: sp_ins, replacement: "a")])],
    );
    local d5b = DiagDoc(
        code: "W_INS2",
        severity: #warning,
        title: "ins2",
        primary_span: sp_ins,
        labels: [],
        notes: [],
        repairs: [Repair(title: "ins b", safety: #machineSafe, edits: [TextEdit(span: sp_ins, replacement: "b")])],
    );

    // Multi-file repair regressions (P0-3 Counterexamples A & B + >2^30 offset):
    local mf_doc1 = DiagDoc(
        code: "E_MF1",
        severity: #error,
        title: "multi-file",
        primary_span: diag_span(0, 0, 2),
        labels: [],
        notes: [],
        repairs: [Repair(
            title: "mf",
            safety: #machineSafe,
            edits: [
                TextEdit(span: diag_span(0, 0, 2), replacement: "a"),
                TextEdit(span: diag_span(1, 10, 20), replacement: "b"),
            ],
        )],
    );
    local mf_doc2 = DiagDoc(
        code: "E_MF2",
        severity: #error,
        title: "overlap file 1",
        primary_span: diag_span(1, 12, 18),
        labels: [],
        notes: [],
        repairs: [Repair(title: "f1", safety: #machineSafe, edits: [TextEdit(span: diag_span(1, 12, 18), replacement: "c")])],
    );
    local mf_doc3 = DiagDoc(
        code: "E_MF3",
        severity: #error,
        title: "disjoint file 0",
        primary_span: diag_span(0, 10, 15),
        labels: [],
        notes: [],
        repairs: [Repair(title: "f0", safety: #machineSafe, edits: [TextEdit(span: diag_span(0, 10, 15), replacement: "d")])],
    );
    local mf_big = DiagDoc(
        code: "E_BIG",
        severity: #error,
        title: "large offset > 2^30",
        primary_span: diag_span(0, 2000000000, 2000000010),
        labels: [],
        notes: [],
        repairs: [Repair(title: "big", safety: #machineSafe, edits: [TextEdit(span: diag_span(0, 2000000000, 2000000010), replacement: "z")])],
    );
    local mf_plan_a = build_fix_plan(diag_bag_push(diag_bag_push(diag_bag_new(), mf_doc1), mf_doc2), #machineSafe);
    local mf_plan_b = build_fix_plan(diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_new(), mf_doc1), mf_doc3), mf_big), #machineSafe);

    local bag = diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_push(diag_bag_new(), d3), d2), d1), d4);
    local ins_bag = diag_bag_push(diag_bag_push(diag_bag_new(), d5a), d5b);
    local ins_plan = build_fix_plan(ins_bag, #machineSafe);
    local remark_only = diag_bag_push(diag_bag_new(), d3);
    local plan = build_fix_plan(bag, #machineSafe);
    local plain = render_diag_plain(d1);
    local ansi = render_diag_ansi(d1);
    local js = render_bag_json(bag);
    local san = sanitize_diag_u8([97, 7, 98]);
    local san_astral = sanitize_diag_u8([131070, -1, 1114111]);
    local jesc = json_escape_u8([97, 34, 92, 10, 9, 27]);
    local jesc_uni = json_escape_u8([233, 128512, 131070, -1]);

    local ok = diag_bag_len(bag) == 4
        && diag_bag_error_count(bag) == 1
        && diag_bag_warning_count(bag) == 2
        && diag_bag_has_errors(bag)
        && !diag_bag_has_fatal(remark_only, true)
        && plan.entries.len == 2
        && plan.skipped_overlapping == 1
        && ins_plan.entries.len == 1
        && ins_plan.skipped_overlapping == 1
        && mf_plan_a.entries.len == 1
        && mf_plan_a.skipped_overlapping == 1
        && mf_plan_b.entries.len == 3
        && mf_plan_b.skipped_overlapping == 0
        && len(plain) > 30
        && len(ansi) > len(plain)
        && len(js) > 80
        && san == "a\\u{0007}b"
        && san_astral == "\\u{1fffe}\\u{fffd}\\u{10ffff}"
        && jesc == "a\\\"\\\\\\n\\t\\u001b"
        && jesc_uni == "\\u00e9\\ud83d\\ude00\\ud83f\\udffe\\ufffd";
    if ok { 404 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_diag", &with_main(DIAG_SRC, main)?, "int:404")
}

#[test]
fn intern_l0_4way_differential_parity_interner_symspell_d1_d2() -> TestRes {
    let main = r#"
main() -> int = {
    local it0 = interner_new();
    local r1 = interner_intern(it0, "grants");
    local r2 = interner_intern(r1[0], "prelude");
    local r3 = interner_intern(r2[0], "grants");
    local s_grants = r1[1];
    local s_prelude = r2[1];

    local sm = sym_map_set(sym_map_new(4), s_prelude, 88);
    local ss = sym_set_remove(sym_set_insert(sym_set_insert(sym_set_new(4), s_grants), s_prelude), s_grants);

    // Bytes: "grants" = [103,114,97,110,116,115], "prelude" = [112,114,101,108,117,100,101]
    local w_grants = [103, 114, 97, 110, 116, 115];
    local w_prelude = [112, 114, 101, 108, 117, 100, 101];
    local sp = spelling_insert(spelling_insert(spelling_new(), s_grants, w_grants), s_prelude, w_prelude);

    // Distance-1: deletion ("grnts"), substitution ("granzs"), transposition ("grnats")
    local d1_del = spelling_suggest(sp, [103, 114, 110, 116, 115], 1, 3);
    local d1_sub = spelling_suggest(sp, [103, 114, 97, 110, 122, 115], 1, 3);
    local d1_tr = spelling_suggest(sp, [103, 114, 110, 97, 116, 115], 1, 3);
    // Distance-2: pure 2-deletion ("prlde" -> "prelude") and 2-substitution ("prxludx" -> "prelude")!
    local d2_del2 = spelling_suggest(sp, [112, 114, 108, 100, 101], 2, 3);
    local d2_sub2 = spelling_suggest(sp, [112, 114, 120, 108, 117, 100, 120], 2, 3);

    // Verify rolling_delete2_hash matches direct hash of "prlde"
    local rh_pre = rolling_build(w_prelude);
    local rh_prlde = rolling_build([112, 114, 108, 100, 101]);
    local h_d2_match = rolling_delete2_hash(rh_pre, 2, 4) == rolling_slice(rh_prlde, 0, 5);

    local s0_del = d1_del[0] else #outOfBounds -> Suggestion(sym: sym_id(-1), dist: 9);
    local s0_sub = d1_sub[0] else #outOfBounds -> Suggestion(sym: sym_id(-1), dist: 9);
    local s0_tr = d1_tr[0] else #outOfBounds -> Suggestion(sym: sym_id(-1), dist: 9);
    local s0_d2a = d2_del2[0] else #outOfBounds -> Suggestion(sym: sym_id(-1), dist: 9);
    local s0_d2b = d2_sub2[0] else #outOfBounds -> Suggestion(sym: sym_id(-1), dist: 9);

    local ok = interner_len(r3[0]) == 2
        && sym_id_raw(s_grants) == sym_id_raw(r3[1])
        && (interner_resolve(r3[0], s_prelude) else #outOfBounds -> "") == "prelude"
        && (sym_map_get(sm, s_prelude) else #notFound -> -1) == 88
        && !sym_set_contains(ss, s_grants)
        && sym_set_contains(ss, s_prelude)
        && h_d2_match
        && s0_del.dist == 1 && sym_id_raw(s0_del.sym) == sym_id_raw(s_grants)
        && s0_sub.dist == 1 && sym_id_raw(s0_sub.sym) == sym_id_raw(s_grants)
        && s0_tr.dist == 1 && sym_id_raw(s0_tr.sym) == sym_id_raw(s_grants)
        && s0_d2a.dist == 2 && sym_id_raw(s0_d2a.sym) == sym_id_raw(s_prelude)
        && s0_d2b.dist == 2 && sym_id_raw(s0_d2b.sym) == sym_id_raw(s_prelude);
    if ok { 505 } else { 0 }
};
"#;
    assert_4way_and_aot_hygiene("r8_l0_intern", &with_main(INTERN_SRC, main)?, "int:505")
}

#[test]
fn hash_l0_4way_differential_parity_matches_blake3_and_zed_hash() -> TestRes {
    // Live Rust zed_hash cross-checks:
    // 1. 3-chunk uneven Merkle tree (18-byte framed header + 2,048 payload = 2,066 bytes)
    let payload: Vec<u8> = (0..2048usize).map(|i| (i % 251) as u8).collect();
    let mut rust_h = RustHasher::with_domain("");
    rust_h.write_bytes(&payload);
    let expected_merkle_hex = rust_h.finish().to_hex();

    // 2. Exact FNV-1a 64-bit and SplitMix64(42) outputs
    let expected_fnv_foobar = fnv1a_64(b"foobar");
    let mut rust_rng = SplitMix64::new(42);
    let expected_sm_1 = rust_rng.next_u64();
    let expected_sm_2 = rust_rng.next_u64();

    let main = format!(
        r#"
main() -> int = {{
    // Official BLAKE3-256 vectors: "" and "abc"
    local h_empty = digest_to_hex(blake3_u8([]));
    local h_abc = digest_to_hex(blake3_bytes(Bytes(97, 98, 99)));

    // 3-chunk uneven Merkle tree (2,066 bytes: matches Rust zed_hash::Hasher::with_domain("") + write_bytes)
    local buf_merkle = loop {{
        initial i = 0;
        // Header: KIND_CUSTOM_DOMAIN(0), len("")=0 (8 LE bytes), KIND_BYTES(9), len(2048)=0x0800 (8 LE bytes)
        initial out = [0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0, 8, 0, 0, 0, 0, 0, 0];
        while i < 2048;
        out' = out.push(i mod 251);
        i' = i + 1;
    }}.out;
    local h_merkle = digest_to_hex(blake3_u8(buf_merkle));

    // Domain separation, length framing, & full unbounded-BigInt injectivity (0 != 2^64)
    local ha = hasher_finalize(hasher_write_int(hasher_new(#ast), 42));
    local hz = hasher_finalize(hasher_write_int(hasher_new(#zir), 42));
    local hb0 = hasher_finalize(hasher_write_int(hasher_new(#value), 0));
    local hb64 = hasher_finalize(hasher_write_int(hasher_new(#value), shl(1, 64)));
    local f1 = hasher_finalize(hasher_write_u8_slice(hasher_write_u8_slice(hasher_new(#source), [97, 98]), [99]));
    local f2 = hasher_finalize(hasher_write_u8_slice(hasher_write_u8_slice(hasher_new(#source), [97]), [98, 99]));

    // Cross-check exact FNV-1a 64-bit ("foobar") and SplitMix64(42) against Rust zed_hash!
    local fnv_fb = fnv1a_64_u8([102, 111, 111, 98, 97, 114]);
    local p0 = prng_new(42);
    local s1 = prng_next(p0);
    local s2 = prng_next(s1[0]);
    local sp_a = prng_next(prng_split(p0, 0));
    local sp_b = prng_next(prng_split(p0, 1));

    // Unboxed DetHash domain separation
    local dh1 = det_hash_u8(1, [102, 111, 111]);
    local dh2 = det_hash_u8(2, [102, 111, 111]);

    local ok = h_empty == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262"
        && h_abc == "6437b3ac38465133ffb63b75273a8db548c558465d79db03fd359c6cd5bd9d85"
        && h_merkle == "{expected_merkle_hex}"
        && !digest_eq(ha, hz)
        && !digest_eq(hb0, hb64)
        && !digest_eq(f1, f2)
        && fnv_fb == {expected_fnv_foobar}
        && s1[1] == {expected_sm_1}
        && s2[1] == {expected_sm_2}
        && sp_a[1] != sp_b[1]
        && dh1 != dh2;
    if ok {{ 606 }} else {{ 0 }}
}};
"#
    );
    assert_4way_and_aot_hygiene("r8_l0_hash", &with_main(HASH_SRC, &main)?, "int:606")
}

#[test]
fn multi_unit_workspace_links_all_six_l0_modules_together() -> TestRes {
    let tmp = TempDir::new("ws6")?;
    fs::write(tmp.dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(tmp.dir.join("span.zed"), SPAN_SRC)?;
    fs::write(tmp.dir.join("ds.zed"), DS_SRC)?;
    fs::write(tmp.dir.join("num.zed"), NUM_SRC)?;
    fs::write(tmp.dir.join("diag.zed"), DIAG_SRC)?;
    fs::write(tmp.dir.join("intern.zed"), INTERN_SRC)?;
    fs::write(tmp.dir.join("hash.zed"), HASH_SRC)?;

    let main_src = r#"
import span.{LineCol, byte_pos, source_map_add, source_map_line_col, source_map_new};
import ds.{digraph_from_edges, radix_sort_nonneg, topoSort};
import num.{rat_add, rat_new, rat_zero};
import diag.{DiagDoc, Repair, TextEdit, build_fix_plan, diag_bag_new, diag_bag_push, diag_span};
import intern.{interner_intern, interner_new, sym_id_raw};
import hash.{blake3_u8, digest_to_hex};

main() -> int = {
    local sm = source_map_add(source_map_new(), "unit.zed", [97, 10, 98]);
    local lc = source_map_line_col(sm[0], sm[1], byte_pos(2)) else #outOfBounds -> LineCol(line: 0, col: 0);
    local sorted = radix_sort_nonneg([9, 1, 5]);
    local g = digraph_from_edges(3, [0, 1], [1, 2]);
    local topo_ok = match topoSort(g) { #acyclic(o) -> o.len == 3, _ -> false };
    local r = rat_add(rat_new(1, 3) else #divByZero -> rat_zero(), rat_new(1, 6) else #divByZero -> rat_zero());
    local sp = diag_span(0, 0, 1);
    local d = DiagDoc(
        code: "E_WS",
        severity: #error,
        title: "ws",
        primary_span: sp,
        labels: [],
        notes: [],
        repairs: [Repair(title: "fix", safety: #machineSafe, edits: [TextEdit(span: sp, replacement: "x")])],
    );
    local fp = build_fix_plan(diag_bag_push(diag_bag_new(), d), #machineSafe);
    local it = interner_intern(interner_new(), "l0_ws");
    local hx = digest_to_hex(blake3_u8([]));

    local ok = lc.line == 2
        && lc.col == 1
        && (sorted[0] else #outOfBounds -> -1) == 1
        && topo_ok
        && r.num == 1 && r.den == 2
        && fp.entries.len == 1
        && sym_id_raw(it[1]) == 0
        && hx == "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262";
    if ok { 707 } else { 0 }
};
"#;
    let main_path = tmp.dir.join("main.zed");
    fs::write(&main_path, main_src)?;

    let ws = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "multi-unit L0 workspace failed:\n{}",
        ws.render_diagnostics(DiagFormat::Plain)
    );
    let unit = ws
        .compiled
        .as_ref()
        .ok_or("multi-unit L0 workspace missing compiled unit")?;
    let out = run_jit(unit, &RunConfig::default(), None)?;
    assert_eq!(
        out.live_objects, 0,
        "multi-unit L0 workspace leaked objects"
    );
    assert_eq!(out.canonical, "int:707");
    let linked = ws
        .linked_source
        .as_deref()
        .ok_or("multi-unit L0 workspace missing linked_source")?;
    assert_4way_and_aot_hygiene("r8_l0_ws6", linked, "int:707")?;
    Ok(())
}
