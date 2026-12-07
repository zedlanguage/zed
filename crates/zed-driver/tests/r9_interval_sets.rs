//! End-to-end `R9-04b/interval-sets-rust` verification suite:
//! 1. Multi-interval integer type syntax `int[0..<32, 92, 127, ...]` (`design/04-01 §1.2`)
//!    and Luke's `text_escape_needed` benchmark verified across `-10..=70000` and
//!    `i64` extremes in 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//!    Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`).
//! 2. Unified 5-tier adaptive static codegen CLIF assertions (Trivial, 64-bit
//!    bitmask, small linear `K <= 4`, `.rodata` bitset, dense-prefix + sparse-tail
//!    split, and sparse `K > 4` balanced `O(log K)` binary search).
//! 3. Multi-range `match` arms, `is` / `is not` narrowing, `type` aliases, and
//!    non-`int` boxed union scrutinee safety.
//! 4. First-class runtime `IntervalSet` API (`.empty`, `.fromRange`, `[...]`,
//!    range/set `.union`/`.intersect`/`.diff`, `in`/`not in`, `.contains`, `.len`,
//!    `.interval_count`, `.is_empty`, prelude helpers) with Perceus RC balance.
//! 5. Compile-time PE folding + dead setup pruning and `@cryptosafe`/`#secret`
//!    strictly branchless codegen (zero `.rodata` loads, zero `br_table`, zero `brif`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_codegen::{OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source,
    verify_differential,
};
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;
const BITSET_LOAD: &str = "load.i8 notrap aligned readonly";

fn compile_ok(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(name, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{name}] compile errors:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    Ok(unit)
}

fn dump_clif(name: &str, src: &str) -> Result<(CompiledUnit, String), Box<dyn Error>> {
    let unit = compile_ok(name, src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    Ok((unit, clif))
}

fn assert_four_way(tag: &str, src: &str, expected_canonical: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1, "[{tag}] duplicated check");
    assert_eq!(rep.kernel_canonical, expected_canonical, "[{tag}] kernel");
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "[{tag}] kernel != pre-PE JIT"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "[{tag}] pre-PE JIT != post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "[{tag}] post-PE JIT != AOT"
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );
    Ok(())
}

fn fn_clif_section(clif: &str, idx: usize) -> Result<&str, Box<dyn Error>> {
    clif.split("; zed_fn_")
        .nth(idx + 1)
        .ok_or_else(|| format!("missing zed_fn_{idx} in CLIF:\n{clif}").into())
}

fn assert_clif_ct_clean(sec: &str, forbid_brif: bool, label: &str) {
    assert!(
        !sec.contains(BITSET_LOAD)
            && !sec.contains("symbol_value")
            && !sec.contains("br_table")
            && !sec.contains("ushr")
            && !sec.contains("ishl")
            && (!forbid_brif || !sec.contains("brif")),
        "{label} must forbid .rodata, br_table, variable shifts, and secret branches:\n{sec}"
    );
}

#[test]
fn luke_text_escape_needed_type_and_pe_set_match_legacy_4way_and_clif() -> TestRes {
    let src = r#"
ESCAPE_SET = IntervalSet([
    0..<32,
    92,
    127,
    128..=159,
    8234..=8238,
    8294..=8297,
    64976..=65007,
]);

text_escape_type(cp: int) -> bool =
    cp is int[0..<32, 92, 127, 128..=159, 8234..=8238, 8294..=8297, 64976..=65007];

text_escape_pe_set(cp: int) -> bool = cp in ESCAPE_SET;

text_escape_legacy(cp: int) -> bool =
    (cp >= 0 && cp < 32)
    || cp == 92
    || cp == 127
    || (cp >= 128 && cp <= 159)
    || (cp >= 8234 && cp <= 8238)
    || (cp >= 8294 && cp <= 8297)
    || (cp >= 64976 && cp <= 65007);

main() -> (int, int, int, bool) = {
    local sweep = loop {
        initial cp = -10;
        initial hits = 0;
        initial mismatches = 0;
        while cp <= 70000;
        local a = text_escape_type(cp);
        local b = text_escape_pe_set(cp);
        local c = text_escape_legacy(cp);
        cp' = cp + 1;
        hits' = hits + (if a { 1 } else { 0 });
        mismatches' = mismatches + (if a == b && b == c { 0 } else { 1 });
    };
    local extremes_ok =
        !text_escape_type(-9223372036854775808)
        && !text_escape_pe_set(-9223372036854775808)
        && !text_escape_type(9223372036854775807)
        && !text_escape_pe_set(9223372036854775807)
        && !text_escape_type(65534)
        && !text_escape_type(65535)
        && !text_escape_type(65536);
    (sweep.hits, sweep.mismatches, ESCAPE_SET.len(), extremes_ok)
};
"#;
    let (unit, clif) = dump_clif("r9_is_escape", src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for (nid, node) in res.residual_module.nodes.iter_enumerated() {
        assert!(
            !matches!(
                node.kind,
                NodeKind::Prim(PrimOp::SetMake | PrimOp::RangeMake { .. })
            ),
            "post-PE residual ZIR should prune all runtime IntervalSet setup, found {nid:?} {:?}",
            node.kind
        );
    }
    assert!(
        clif.contains(BITSET_LOAD) && clif.contains("symbol_value"),
        "expected dense-prefix .rodata bitset load in CLIF:\n{clif}"
    );
    // Exact count: 32 + 1 + 1 + 32 + 5 + 4 + 32 = 107 codepoints.
    assert_four_way(
        "r9_is_escape",
        src,
        "tuple:(int:107,int:0,int:107,bool:true)",
    )
}

#[test]
fn all_five_lowering_tiers_clif_strategies_and_4way_parity() -> TestRes {
    let mut sparse_ty = String::from("tier5_sparse(x: int) -> bool = x is int[");
    for i in 0..12_i64 {
        if i > 0 {
            sparse_ty.push_str(", ");
        }
        let lo = i * 100_000;
        let _ = write!(sparse_ty, "{lo}..={}", lo + 5);
    }
    sparse_ty.push_str("];\n");

    let src = format!(
        r#"
EMPTY_SET = IntervalSet.empty();
tier1_empty(x: int) -> bool = x in EMPTY_SET;
tier1_univ(x: int) -> bool = x is int[-9223372036854775808..=9223372036854775807];
tier2_bitmask(x: int) -> bool = x is int[0..<32, 34, 60, 62];
tier3_linear(x: int) -> bool = x is int[0..=10, 1000..=1010, 50000];
tier4_bitset(x: int) -> bool = x is int[0..<32, 34, 92, 127, 128..=159, 200..=255];
{sparse_ty}
main() -> (bool, bool, bool, bool, bool, bool, bool, bool, bool, bool) = (
    tier1_empty(5),
    tier1_univ(-123456789),
    tier2_bitmask(34),
    tier2_bitmask(35),
    tier3_linear(1005),
    tier3_linear(999),
    tier4_bitset(220),
    tier4_bitset(199),
    tier5_sparse(1100003),
    tier5_sparse(1100006),
);
"#
    );
    let (_, clif) = dump_clif("r9_is_5tiers", &src)?;
    let offset = if clif.matches("; zed_fn_").count() > 7 {
        1
    } else {
        0
    };
    let f0 = fn_clif_section(&clif, offset)?;
    let f1 = fn_clif_section(&clif, offset + 1)?;
    let f2 = fn_clif_section(&clif, offset + 2)?;
    let f3 = fn_clif_section(&clif, offset + 3)?;
    let f4 = fn_clif_section(&clif, offset + 4)?;
    let f5 = fn_clif_section(&clif, offset + 5)?;
    assert!(
        !f0.contains("brif") && !f0.contains(BITSET_LOAD),
        "tier1 empty:\n{f0}"
    );
    assert!(
        !f1.contains("brif") && !f1.contains(BITSET_LOAD),
        "tier1 univ:\n{f1}"
    );
    assert!(
        f2.contains("ushr") && !f2.contains(BITSET_LOAD) && !f2.contains("brif"),
        "tier2 bitmask64 should be branchless ushr:\n{f2}"
    );
    assert!(
        !f3.contains(BITSET_LOAD) && !f3.contains("brif"),
        "tier3 small linear should be branchless unsigned checks:\n{f3}"
    );
    assert!(
        f4.contains(BITSET_LOAD) && f4.contains("symbol_value"),
        "tier4 bounded span <= 4096 should emit .rodata bitset:\n{f4}"
    );
    assert!(
        f5.contains("brif") && !f5.contains(BITSET_LOAD) && !f5.contains("br_table"),
        "tier5 sparse K>4 should emit binary search tree:\n{f5}"
    );
    assert_four_way(
        "r9_is_5tiers",
        &src,
        "tuple:(bool:false,bool:true,bool:true,bool:false,bool:true,bool:false,bool:true,bool:false,bool:true,bool:false)",
    )
}

#[test]
fn multi_range_match_is_not_narrowing_aliases_and_boxed_non_int_safety() -> TestRes {
    let src = r#"
type EscapeCp = int[0..<32, 92, 127, 128..=159];

classify_match(cp: int) -> int = match cp {
    ((0..<32) | 92 | 127 | (128..=159)) -> 1,
    ((8234..=8238) | (8294..=8297)) -> 2,
    (is int[64976..=65007]) -> 3,
    _ -> 0,
};

check_narrow(x: int) -> int =
    if x is EscapeCp {
        10
    } else if x is not int[100..=200, 300..=400] {
        20
    } else {
        30
    };

check_boxed(x: int | Utf8String | #err) -> (bool, bool, bool, bool) = (
    x is int[0..<32, 92, 127],
    x is not int[0..<32, 92, 127],
    x is int[-9223372036854775808..=9223372036854775807],
    x is not int[-9223372036854775808..=9223372036854775807],
);

main() -> (int, int, int, int, int, int, int, (bool, bool, bool, bool), (bool, bool, bool, bool), (bool, bool, bool, bool)) = (
    classify_match(92),
    classify_match(8236),
    classify_match(64980),
    classify_match(65),
    check_narrow(130),
    check_narrow(500),
    check_narrow(180),
    check_boxed(92),
    check_boxed("hello"),
    check_boxed(#err),
);
"#;
    assert_four_way(
        "r9_is_match_narrow",
        src,
        "tuple:(int:1,int:2,int:3,int:0,int:10,int:20,int:30,tuple:(bool:true,bool:false,bool:true,bool:false),tuple:(bool:false,bool:true,bool:false,bool:true),tuple:(bool:false,bool:true,bool:false,bool:true))",
    )
}

#[test]
fn dynamic_interval_set_api_range_algebra_bsearch_and_rc_4way() -> TestRes {
    let src = r#"
build_dynamic(base: int) -> IntervalSet = {
    local a = IntervalSet([base..<base + 10, base + 5..=base + 20, base + 21]);
    local b = IntervalSet.fromRange(base + 50, base + 60);
    local c = IntervalSet.fromRange(base + 100..<base + 110);
    a.union(b).union(c).diff(base + 8..=base + 12)
};

build_sparse_dynamic(step: int) -> IntervalSet = loop {
    initial i = 0;
    initial acc = IntervalSet.empty();
    while i < 16;
    local lo = i * step;
    i' = i + 1;
    acc' = acc.union(IntervalSet.fromRange(lo, lo + 3));
}.acc;

main() -> (bool, bool, bool, bool, int, int, bool, bool, int, int, int) = {
    local s = build_dynamic(100);
    local rng_u = (0..<10).union(10..=20);
    local rng_i = rng_u.intersect(5..=15);
    local rng_d = rng_u.diff(5..=15);
    local sp = build_sparse_dynamic(1000);
    local empty = IntervalSet.empty();
    local univ = IntervalSet.fromRange(-9223372036854775808, 9223372036854775807);
    (
        105 in s,
        110 in s,
        110 not in s,
        s.contains(155),
        s.len(),
        s.interval_count(),
        empty.is_empty(),
        sp.contains(15002) && !sp.contains(15005),
        sp.interval_count(),
        rng_i.len() + rng_d.len(),
        if univ.contains(-9223372036854775808) && univ.contains(9223372036854775807) { 1 } else { 0 },
    )
};
"#;
    // s = [100..=107] (8) U [113..=121] (9) U [150..=160] (11) U [200..=209] (10) => len=38, K=4
    // rng_u = [0..=20] (21); rng_i = [5..=15] (11); rng_d = [0..=4, 16..=20] (10) => 11+10=21
    assert_four_way(
        "r9_is_dynamic",
        src,
        "tuple:(bool:true,bool:false,bool:true,bool:true,int:38,int:4,bool:true,bool:true,int:16,int:21,int:1)",
    )
}

#[test]
fn cryptosafe_and_secret_forbid_rodata_bitset_and_branches_4way() -> TestRes {
    let src = r#"
ESCAPE_SET = IntervalSet([
    0..<32,
    92,
    127,
    128..=159,
    8234..=8238,
    8294..=8297,
    64976..=65007,
]);

@cryptosafe
cs_bitset_type(cp: int[0..=255]) -> bool =
    cp is int[0..<32, 34, 92, 127, 128..=159, 200..=255];

@cryptosafe
cs_dense_prefix_type(cp: int[0..=70000]) -> bool =
    cp is int[0..<32, 92, 127, 128..=159, 8234..=8238, 8294..=8297, 64976..=65007];

@cryptosafe
cs_pe_in_set(cp: int[0..=70000]) -> bool = cp in ESCAPE_SET;

@cryptosafe
cs_sparse_type(cp: int[0..=100000]) -> bool =
    cp is int[0..=5, 10000..=10005, 20000..=20005, 30000..=30005, 40000..=40005, 50000..=50005];

main() -> (bool, bool, bool, bool, bool, bool, bool, bool) = (
    cs_bitset_type(220),
    cs_bitset_type(180),
    cs_dense_prefix_type(92),
    cs_dense_prefix_type(65),
    cs_pe_in_set(64980),
    cs_pe_in_set(65008),
    cs_sparse_type(40003),
    cs_sparse_type(40010),
);
"#;
    let (_, clif) = dump_clif("r9_is_cryptosafe", src)?;
    for idx in 0..4 {
        let sec = fn_clif_section(&clif, idx)?;
        assert_clif_ct_clean(sec, true, &format!("cryptosafe fn {idx}"));
    }
    assert_four_way(
        "r9_is_cryptosafe",
        src,
        "tuple:(bool:true,bool:false,bool:true,bool:false,bool:true,bool:false,bool:true,bool:false)",
    )
}

#[test]
fn pe_folding_fuses_negation_and_static_queries_4way() -> TestRes {
    let src = r#"
S_A = IntervalSet([0..=10, 20..=30]);
S_B = IntervalSet([5..=25]);
S_U = S_A.union(S_B);
S_I = S_A.intersect(S_B);
S_D = S_A.diff(S_B);

not_in_u(x: int) -> bool = x not in S_U;
in_d(x: int) -> bool = S_D.contains(x);

main() -> (bool, bool, bool, bool, int, int, int, int, bool) = (
    not_in_u(15),
    not_in_u(35),
    in_d(3),
    in_d(10),
    S_U.len(),
    S_I.len(),
    S_D.interval_count(),
    S_I.interval_count(),
    S_D.is_empty(),
);
"#;
    let (unit, _) = dump_clif("r9_is_pe_queries", src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    for (_, node) in res.residual_module.nodes.iter_enumerated() {
        assert!(
            !matches!(
                node.kind,
                NodeKind::Prim(
                    PrimOp::SetMake | PrimOp::SetUnion | PrimOp::SetInter | PrimOp::SetDiff
                )
            ),
            "expected all static IntervalSet ops folded away, found {:?}",
            node.kind
        );
    }
    // S_U = [0..=30] (len 31)
    // S_I = [5..=10, 20..=25] (len 12, K=2)
    // S_D = [0..=4, 26..=30] (len 10, K=2)
    assert_four_way(
        "r9_is_pe_queries",
        src,
        "tuple:(bool:false,bool:true,bool:true,bool:false,int:31,int:12,int:2,int:2,bool:false)",
    )
}

#[test]
fn value_codec_digest_prelude_and_check_diagnostics_coverage() -> TestRes {
    use zed_driver::live_patch::compute_word_digest;
    use zed_driver::{format_word_canonical, format_word_surface, kernel_to_word, word_to_kernel};
    use zed_intern::Interner;
    use zed_kernel::Value;
    use zed_rt::RtContext;

    // Codec round-trip, surface/canonical formatting, and live-patch BLAKE3 digest.
    let mut rt = RtContext::default();
    let interner = Interner::new();
    let v_emp = Value::IntervalSet(vec![]);
    let v_multi = Value::IntervalSet(vec![(0, 31), (92, 92), (128, 159)]);
    let w_emp = kernel_to_word(&mut rt, &v_emp)?;
    let w_multi = kernel_to_word(&mut rt, &v_multi)?;
    let w_multi2 = kernel_to_word(&mut rt, &v_multi)?;
    assert_eq!(word_to_kernel(&rt, w_emp.as_ref(&rt.heap)?)?, v_emp);
    assert_eq!(word_to_kernel(&rt, w_multi.as_ref(&rt.heap)?)?, v_multi);
    assert_eq!(
        format_word_surface(&rt, w_multi.as_ref(&rt.heap)?, &interner),
        "IntervalSet([0..=31, 92..=92, 128..=159])"
    );
    assert_eq!(
        format_word_canonical(&rt, w_multi.as_ref(&rt.heap)?),
        "interval_set:[0..=31,92..=92,128..=159]"
    );
    assert_eq!(
        compute_word_digest(&rt.heap, &w_multi)?,
        compute_word_digest(&rt.heap, &w_multi2)?
    );
    assert_ne!(
        compute_word_digest(&rt.heap, &w_emp)?,
        compute_word_digest(&rt.heap, &w_multi)?
    );
    let w_step = rt.heap.alloc_range_owned(0, 10, 2, true)?;
    let w_step_tup = rt.heap.alloc_tuple_owned(&[&w_step])?;
    assert!(word_to_kernel(&rt, w_step.as_ref(&rt.heap)?).is_err());
    assert!(word_to_kernel(&rt, w_step_tup.as_ref(&rt.heap)?).is_err());
    assert!(format_word_surface(&rt, w_step.as_ref(&rt.heap)?, &interner).contains(" by 2"));
    let w_open = rt.heap.alloc_range_open_owned(0, 1)?;
    assert!(format_word_surface(&rt, w_open.as_ref(&rt.heap)?, &interner).contains(".."));
    let w_empty_tup = rt.heap.alloc_tuple_owned(&[])?;
    let w_ap = rt.heap.alloc_atom_payload_owned(1, &w_empty_tup)?;
    assert!(format_word_surface(&rt, w_ap.as_ref(&rt.heap)?, &interner).starts_with('#'));
    rt.heap.release(w_ap)?;
    rt.heap.release(w_empty_tup)?;
    rt.heap.release(w_open)?;
    rt.heap.release(w_step_tup)?;
    rt.heap.release(w_step)?;
    rt.heap.release(w_emp)?;
    rt.heap.release(w_multi)?;
    rt.heap.release(w_multi2)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn variadic_ctor_and_interval_set_check_diagnostics_coverage() -> TestRes {
    // Variadic ctor, empty ctor, and typechecker diagnostic coverage.
    let ok_src = r#"
main() -> (int, int, bool) = {
    local e = IntervalSet();
    local v = IntervalSet(0..<10, 20, 30..=35);
    (e.interval_count(), v.len(), 20 in v)
};
"#;
    assert_four_way("r9_is_variadic", ok_src, "tuple:(int:0,int:17,bool:true)")?;

    for bad_src in [
        "main() -> IntervalSet = IntervalSet(\"bad\");",
        "main() -> IntervalSet = IntervalSet.empty(1);",
        "main() -> IntervalSet = IntervalSet.fromRange();",
        "main() -> IntervalSet = IntervalSet.unknown();",
        "main() -> bool = \"x\" in IntervalSet.empty();",
        "main() -> int = IntervalSet.empty().len(1);",
        "main() -> int = IntervalSet.empty().interval_count(1);",
        "main() -> bool = IntervalSet.empty().is_empty(1);",
        "main() -> bool = IntervalSet.empty().contains();",
        "main() -> IntervalSet = IntervalSet.empty().union();",
        "main() -> IntervalSet = IntervalSet.empty().bogus();",
        "main() -> IntervalSet = (0..).union(1..=5);",
    ] {
        let u = compile_source("bad_is.zed", bad_src, CompileConfig::default())?;
        assert!(u.has_errors(), "expected type error for:\n{bad_src}");
    }
    Ok(())
}

#[test]
fn pe_preserves_atom_bubbling_on_in_not_in_and_contains_4way() -> TestRes {
    let src = r#"
S = IntervalSet([0..=5, 10..=15]);

f_in(x: int | #err) -> bool | #err = x in S;
f_not_in(x: int | #err) -> bool | #err = x not in S;
f_contains(x: int | #err) -> bool | #err = S.contains(x);
f_div_in(d: int) -> bool | #divByZero = (1 div d) in S;
f_div_not_in(d: int) -> bool | #divByZero = (1 div d) not in S;
f_div_contains(d: int) -> bool | #divByZero = S.contains(1 div d);
f_pure(x: int) -> bool = x in S;

tag_b(v: bool | #divByZero | #err) -> int = match v {
    true -> 1,
    false -> 0,
    #divByZero -> 10,
    #err -> 20,
};

main() -> (int, int, int, int, int, int, int, int, int, bool) = (
    tag_b(f_div_in(0)),
    tag_b(f_div_not_in(0)),
    tag_b(f_div_contains(0)),
    tag_b(f_in(#err)),
    tag_b(f_not_in(#err)),
    tag_b(f_contains(#err)),
    tag_b(f_in(3)),
    tag_b(f_not_in(3)),
    tag_b(f_contains(12)),
    f_pure(12),
);
"#;
    assert_four_way(
        "r9_is_pe_atom_bubble",
        src,
        "tuple:(int:10,int:10,int:10,int:20,int:20,int:20,int:1,int:0,int:1,bool:true)",
    )
}

#[test]
fn array_wrapped_interval_set_ctor_bubbles_nested_atoms_4way() -> TestRes {
    let src = r#"
mk_single(d: int) -> IntervalSet | #divByZero = IntervalSet([0..=5, 1 div d]);
mk_variadic(d: int) -> IntervalSet | #divByZero = IntervalSet(0..=5, 1 div d);

tag_iset(v: IntervalSet | #divByZero) -> int = match v {
    #divByZero -> 10,
    s -> s.len(),
};

mk_multi_tag(d: int, fail: bool) -> int = {
    local second: int | #err = if fail { #err } else { 9 };
    match IntervalSet([1 div d, second]) {
        #errs(_) -> 99,
        #divByZero -> 10,
        #err -> 20,
        s -> s.len(),
    }
};

main() -> (int, int, int, int, int, int, int) = (
    tag_iset(mk_single(0)),
    tag_iset(mk_single(1)),
    tag_iset(mk_variadic(0)),
    mk_multi_tag(0, true),
    mk_multi_tag(0, false),
    mk_multi_tag(1, true),
    mk_multi_tag(1, false),
);
"#;
    assert_four_way(
        "r9_is_ctor_atom_bubble",
        src,
        "tuple:(int:10,int:6,int:10,int:99,int:10,int:20,int:2)",
    )
}

#[test]
fn or_pattern_interval_set_matches_boxed_unions_safely_4way() -> TestRes {
    let src = r#"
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
    assert_four_way(
        "r9_is_or_pat_boxed",
        src,
        "tuple:(int:0,int:1,int:0,int:2,int:1,int:0,int:1,int:2,int:0)",
    )
}

#[test]
fn secret_outside_cryptosafe_nested_pats_and_zero_shift_clif_4way() -> TestRes {
    let src = r#"
SMALL_SET = IntervalSet([0..=10, 20..=30]);
BIG_SET = IntervalSet([0..<32, 34, 92, 127, 128..=159, 200..=255]);

sec_small_is(x: int[0..=60] with taint(#secret)) -> bool = x is int[0..=10, 20..=30];
sec_small_in(x: int[0..=60] with taint(#secret)) -> bool = x in SMALL_SET;
sec_big_in(x: int[0..=255] with taint(#secret)) -> bool = x in BIG_SET;
sec_rhs_in(x: int, s: IntervalSet with taint(#secret)) -> bool = x in s;
sec_recv_contains(x: int, s: IntervalSet with taint(#secret)) -> bool = s.contains(x);

@cryptosafe
cs_small_span(cp: int[0..=60]) -> bool = cp is int[0..=10, 20..=30];

@cryptosafe
cs_compound_pats(
    p: (int[0..=60] with taint(#secret), bool),
    r: { v: int[0..=60] },
    a: #ok(int[0..=60]) | #none,
) -> int = {
    local t1 = match p { (((0..=10) | (20..=30)), true) -> 1, _ -> 0 };
    local t2 = match r { { v: ((0..=10) | (20..=30)) } -> 2, _ -> 0 };
    local t3 = match a { #ok((0..=10) | (20..=30)) -> 4, _ -> 0 };
    t1 + t2 + t3
};

main() -> (bool, bool, bool, bool, bool, bool, int, int) = {
    local dyn_s = IntervalSet([0..=10, 20..=30]);
    (
        sec_small_is(25),
        sec_small_in(15),
        sec_big_in(220),
        sec_rhs_in(25, dyn_s),
        sec_recv_contains(15, dyn_s),
        cs_small_span(5),
        cs_compound_pats((25, true), { v: 5 }, #ok(28)),
        cs_compound_pats((15, true), { v: 15 }, #none),
    )
};
"#;
    let (unit, clif) = dump_clif("r9_is_secret_ct", src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let set_cnt = res
        .residual_module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::SetContains)))
        .count();
    let ct_cnt = res
        .residual_module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::RangeContains)))
        .count();
    assert_eq!(set_cnt, 0, "secret in/contains must use CT RangeContains");
    assert!(ct_cnt >= 6, "expected CT RangeContains ops");
    for idx in [0usize, 1, 2, 5] {
        assert_clif_ct_clean(fn_clif_section(&clif, idx)?, true, &format!("CT fn {idx}"));
    }
    assert_clif_ct_clean(fn_clif_section(&clif, 6)?, false, "CT compound-pat fn");
    assert_four_way(
        "r9_is_secret_ct",
        src,
        "tuple:(bool:true,bool:false,bool:true,bool:true,bool:false,bool:true,int:7,int:0)",
    )
}

#[test]
fn nested_or_pattern_where_guard_and_boxed_fast_mode_zero_rc_leaks_4way() -> TestRes {
    let src = r#"
nested_guard(p: (int, { v: int })) -> int = match p {
    ((0 | 1), { v: }) where v > 5 -> v * 2,
    ((0 | 1), { v: }) -> v,
    (2, { v: }) -> v + 100,
    (_, { v: }) -> -v,
};

check_fast(x: int) -> bool = x is int[0..=5, 10..=15];

main() -> (int, int) = {
    local s = IntervalSet([0..=5, 10..=15]);
    local total = loop {
        initial i = 0;
        initial acc = 0;
        while i < 64;
        local k = i mod 4;
        local v = (i mod 10) + 1;
        i' = i + 1;
        acc' = acc
            + nested_guard((k, { v: v }))
            + (if k in s && check_fast(v) { 1 } else { 0 });
    }.acc;
    (total, s.len())
};
"#;
    let speed = verify_differential("r9_is_rc_speed", src, &OracleConfig::default())?;
    let fast = verify_differential(
        "r9_is_rc_fast",
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.max_check_executions, 1);
    assert_eq!(fast.max_check_executions, 1);
    assert_eq!(speed.kernel_canonical, speed.jit_pre_pe_canonical);
    assert_eq!(speed.jit_pre_pe_canonical, speed.jit_post_pe_canonical);
    assert_eq!(speed.jit_post_pe_canonical, speed.aot_canonical);
    assert_eq!(speed.kernel_canonical, fast.jit_pre_pe_canonical);
    assert_eq!(fast.jit_pre_pe_canonical, fast.jit_post_pe_canonical);
    assert_eq!(fast.jit_post_pe_canonical, fast.aot_canonical);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(fast.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    // Verify zero runtime/heap-alloc calls for inline TestIntervalSet under enable_proof_opts=false.
    let unit = compile_ok("r9_is_rc_fast_clif", src)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let fast_clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Fast,
        false,
    )?;
    let check_fast_sec = fn_clif_section(&fast_clif, 1)?;
    assert!(
        !check_fast_sec.contains("call "),
        "inline TestIntervalSet under enable_proof_opts=false must emit zero runtime/alloc calls:\n{check_fast_sec}"
    );
    Ok(())
}
