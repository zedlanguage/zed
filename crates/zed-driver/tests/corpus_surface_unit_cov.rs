//! End-to-end 4-way differential parity and edge-case coverage for all
//! corpus-31 `SyntaxMode::DotAssign` surface features:
//! - Strict `int(Utf8String)` and `f64(Utf8String)` casts (const-pruned & runtime)
//! - Unicode scalar `char32(int | Utf8String)` boundary validation
//! - Collection primitives `.sum`, `.first`, `.last`, `.concat(sep)`, `.foldl`,
//!   `.flatMap`, `Utf8String.sliceCodePoints(range)`, `::len`, `::card`, `::domain`
//! - Nested `TupleParam` destructuring and minimal closure captures
//! - `@sanitizer sanitize` HTML escaping & named-field atom positional/named/
//!   reordered/record payloads
//! - `Stmt::IndexedDef` and `Lines.map(...)` under `SyntaxMode::DotAssign`
//! - Negative controls & mode-aware formatting round-trip verification

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::taint::{
    E_TAINT_PARAM_VIOLATION, E_TAINT_RETURN_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
};
use zed_driver::{
    CompileConfig, OracleConfig, SyntaxMode, compile_source_with_mode,
    compile_source_with_mode_and_taint, format_source_verified_with_mode, format_source_with_mode,
    verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way_dot(name: &str, src: &str, expected: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{name}: kernel vs pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{name}: pre-PE vs post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{name}: post-PE vs AOT"
    );
    assert_eq!(
        rep.aot_canonical, expected,
        "{name}: expected canonical mismatch"
    );
    Ok(())
}

#[test]
fn string_to_int_and_f64_casts_4way_const_and_runtime_edges() -> TestRes {
    let src = r#"
parse_i(s: Utf8String) -> int = int(s) else #invalid -> -999;
parse_f(s: Utf8String) -> f64 = f64(s) else #invalid -> -1.0;

main() -> (int, int, int, int, int, int, f64, f64, f64) {
  c_ok = int("-42");
  c_lead = int("007");
  c_bad = int("0x1F") else #invalid -> 11;
  r_ok = parse_i("+12345");
  r_bad_ws = parse_i(" 5");
  r_bad_empty = parse_i("");
  cf_ok = f64("2.5");
  rf_ok = parse_f("-1.25e1");
  rf_bad = parse_f("NaN");
  (c_ok, c_lead, c_bad, r_ok, r_bad_ws, r_bad_empty, cf_ok, rf_ok, rf_bad)
}
"#;
    assert_4way_dot(
        "str_int_f64_casts",
        src,
        "tuple:(int:-42,int:7,int:11,int:12345,int:-999,int:-999,f64:0x4004000000000000,f64:0xc029000000000000,f64:0xbff0000000000000)",
    )
}

#[test]
fn char32_int_and_string_boundaries_4way_parity() -> TestRes {
    let src = r#"
to_cp(n: int) -> int = char32(n) else #invalid -> -1;
str_cp(s: Utf8String) -> int = char32(s) else #invalid -> -2;

main() -> (int, int, int, int, int, int, int, int, int, int) {
  lit_pct = char32("%");
  lit_multi_bad = char32("ab") else #invalid -> -3;
  lit_empty_bad = char32("") else #invalid -> -4;
  b_neg = to_cp(-1);
  b_zero = to_cp(0);
  b_low_max = to_cp(55295);
  b_surr_lo = to_cp(55296);
  b_surr_hi = to_cp(57343);
  b_high_min = to_cp(57344);
  b_over = to_cp(1114112) + str_cp("A");
  (lit_pct, lit_multi_bad, lit_empty_bad, b_neg, b_zero, b_low_max, b_surr_lo, b_surr_hi, b_high_min, b_over)
}
"#;
    assert_4way_dot(
        "char32_boundaries",
        src,
        "tuple:(int:37,int:-3,int:-4,int:-1,int:0,int:55295,int:-1,int:-1,int:57344,int:64)",
    )
}

#[test]
fn collection_methods_empty_singleton_multi_and_captures_4way_parity() -> TestRes {
    let src = r#"
main() -> (int, f64, int, int, Utf8String, Utf8String, Utf8String, int, int, Utf8String, Utf8String) {
  empty_i: [int] = [];
  empty_f: [f64] = [];
  empty_s: [Utf8String] = [];
  bias = 10;
  single = [7];
  nums = [1, 2, 3, 4];
  fnums = [1.5, 2.5, 4.0];

  sum_i = empty_i.sum + single.sum + nums.sum;
  sum_f = empty_f.sum + fnums.sum;

  f_empty = empty_i.first else #none -> -1;
  l_empty = empty_i.last else #none -> -2;
  f_single = single.first else #none -> 0;
  l_single = single.last else #none -> 0;
  f_multi = nums.first else #none -> 0;
  l_multi = nums.last else #none -> 0;
  fl_total = f_empty + l_empty + f_single + l_single + f_multi + l_multi;

  s_acc, b_acc = nums.foldl((0, 0), ((s, b), x) -> (s + x + bias, max(b, s + x)));
  e_acc = empty_i.foldl(99, (acc, x) -> acc + x);
  flat_multi = [1, 2, 3].flatMap(x -> [x, x + bias]);
  flat_empty = empty_i.flatMap(x -> [x]);
  fold_flat = s_acc + b_acc + e_acc + flat_multi.sum + flat_empty.sum;

  j_empty = empty_s.concat("-");
  j_single = ["solo"].concat("-");
  j_multi = ["a", "b", "c"].concat(":");

  m = { "k2" -> 20, "k1" -> 10 };
  dom_m = m::domain;
  dom_a = nums::domain;
  dom_s = dom_m::domain;
  dom_stats = dom_m::card + dom_a::len + dom_s::card + m.sum + (m.first else #none -> 0) + (m.last else #none -> 0);
  red_max = nums >< max else #empty -> 0;
  red_min = nums >< min else #empty -> 0;

  sl_excl = "abcdef".sliceCodePoints(1..<4);
  sl_incl = "abcdef".sliceCodePoints(1..=4);
  sl_empty = "abcdef".sliceCodePoints(4..<2);
  (
    sum_i,
    sum_f,
    fl_total,
    fold_flat,
    j_empty,
    j_single,
    j_multi,
    dom_stats,
    red_max * 10 + red_min,
    sl_excl ++ "|" ++ sl_incl,
    sl_empty,
  )
}
"#;
    assert_4way_dot(
        "coll_methods_edges",
        src,
        "tuple:(int:17,f64:0x4020000000000000,int:16,int:231,str:\"\",str:\"solo\",str:\"a:b:c\",int:68,int:41,str:\"bcd|bcde\",str:\"\")",
    )
}

#[test]
fn sanitize_html_escaping_and_named_atom_payloads_4way_parity() -> TestRes {
    let src = r#"
type Msg = #note(text: Utf8String) | #pair(left: int, right: int) | #empty;

render(m: Msg) -> Utf8String = match m {
  #note(text:) -> sanitize(text),
  #pair(right:, left:) -> "${left}:${right}",
  #empty -> "none",
};

main() -> (Utf8String, Utf8String, Utf8String) {
  a = render(#note(text: "<script>&\"'"));
  b = render(#pair(right: 9, left: 4));
  c = render(#empty);
  (a, b, c)
}
"#;
    assert_4way_dot(
        "sanitize_and_named_atoms",
        src,
        "tuple:(str:\"&lt;script&gt;&amp;&quot;&#39;\",str:\"4:9\",str:\"none\")",
    )
}

#[test]
fn named_atom_positional_and_named_patterns_stmt_indexed_def_and_lines_map_4way_parity() -> TestRes
{
    let src = r#"
struct Item { code: int, weight: int }
type RecAtom = #fileTooLarge(name: Utf8String, len: int)
             | #one(item: Item)
             | #pt({ x: int, y: int })
             | #none;

eval_named(v: RecAtom) -> int = match v {
  #fileTooLarge(len: 0, name: _) -> 100,
  #fileTooLarge(len:, name:) -> len + name::len,
  #one(item:) -> item.code + item.weight,
  #pt(x: 0, y:) -> y + 50,
  #pt(x:, y:) -> x + y,
  #none -> 0,
};

eval_pos(v: RecAtom) -> int = match v {
  #fileTooLarge(name, len) -> len * 10 + name::len,
  #one(it) -> it.code * 10 + it.weight,
  #pt(r) -> r.x * 10 + r.y,
  #none -> 0,
};

prefix_sum(n: int) -> int {
  p[i in 0..<n] = p[i - 1] + i + 1 with p[-1] = 0;
  p[n - 1] else #notFound -> 0
}

wrap_lines(ls: Lines) -> Lines = ls.map(l -> "[${l}]");

main() -> (int, int, Utf8String) {
  t1 = eval_named(#fileTooLarge(len: 5, name: "abc"))
     + eval_named(#fileTooLarge(name: "zz", len: 0))
     + eval_named(#one(item: Item(code: 3, weight: 4)))
     + eval_named(#pt({ x: 0, y: 7 }))
     + eval_named(#pt({ x: 2, y: 9 }))
     + eval_pos(#fileTooLarge("hi", 4));
  t2 = prefix_sum(6);
  joined = wrap_lines(["a", "b"]).concat(",");
  (t1, t2, joined)
}
"#;
    assert_4way_dot(
        "named_pos_stmt_indexed_lines_map",
        src,
        "tuple:(int:225,int:21,str:\"[a],[b]\")",
    )
}

#[test]
fn dot_assign_negative_controls_and_mode_formatting_roundtrip() -> TestRes {
    // 1. Legacy `local` inside block MUST fail closed with `E_RETIRED_LOCAL_BINDING` under DotAssign.
    let bad_local = "main() -> int {\n  local x = 1;\n  x\n}\n";
    let res_local = compile_source_with_mode(
        "neg_local",
        bad_local,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        res_local.has_errors()
            && res_local
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == "E_RETIRED_LOCAL_BINDING"),
        "expected E_RETIRED_LOCAL_BINDING, got {:?}",
        res_local.diagnostics
    );

    // 2. Non-numeric `.sum` MUST fail closed.
    let bad_sum = "main() -> int = [\"a\", \"b\"].sum;\n";
    let res_sum = compile_source_with_mode(
        "neg_sum",
        bad_sum,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(res_sum.has_errors(), "expected error on [Utf8String].sum");

    // 3. Invalid `sliceCodePoints` argument type MUST fail closed.
    let bad_slice = "main() -> Utf8String = \"abc\".sliceCodePoints(\"bad\");\n";
    let res_slice = compile_source_with_mode(
        "neg_slice",
        bad_slice,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        res_slice.has_errors(),
        "expected error on sliceCodePoints(Utf8String)"
    );

    // 4. `flatMap` callback returning non-collection MUST fail closed.
    let bad_flat = "main() -> [int] = [1, 2].flatMap(x -> x + 1);\n";
    let res_flat = compile_source_with_mode(
        "neg_flat",
        bad_flat,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        res_flat.has_errors(),
        "expected error on flatMap returning scalar"
    );

    // 5. Mode-aware verified formatting round-trip (`DotAssign` & `Legacy`).
    let dot_src = "main() -> int {\n  r = loop i {\n    initial .s = 0;\n    s' = s + i;\n    while i < 4;\n  };\n  r.s\n}\n";
    let f1 = format_source_verified_with_mode("fmt_dot", dot_src, SyntaxMode::DotAssign)?;
    let f2 = format_source_with_mode("fmt_dot", &f1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(f1.formatted, f2.formatted);

    let leg_src = "main() -> int = {\n  local x = 40;\n  x + 2\n};\n";
    let lf1 = format_source_verified_with_mode("fmt_leg", leg_src, SyntaxMode::Legacy)?;
    let lf2 = format_source_with_mode("fmt_leg", &lf1.formatted, SyntaxMode::Legacy)?;
    assert_eq!(lf1.formatted, lf2.formatted);

    // 6. Custom taint lattice plumbing: default lattice fails closed on `#untrusted` vs `#user`,
    //    custom `#untrusted <= #user` compiles cleanly with ZIR, and removing `sanitize` fails closed.
    let taint_src = "page(lines: Lines with taint(#user)) -> Lines with taint(#clean) {\n  lines.map(l -> \"<li>${sanitize(l)}</li>\")\n}\nmain(m: MainArgs) {\n  m.stdout <- page(m.stdin);\n}\n";
    let def_taint = compile_source_with_mode(
        "taint_default_fail",
        taint_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        def_taint
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_PARAM_VIOLATION),
        "expected E_TAINT_PARAM_VIOLATION under default lattice"
    );
    let mut lat = TaintLattice::standard();
    let user_id = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, user_id)?;
    let custom_taint = TaintConfig::standard().with_lattice(lat);
    let ok_taint = compile_source_with_mode_and_taint(
        "taint_custom_ok",
        taint_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
        Some(&custom_taint),
    )?;
    assert!(!ok_taint.has_errors() && ok_taint.elaborated().is_some());
    let unsan_src = taint_src.replace("${sanitize(l)}", "${l}");
    let bad_taint = compile_source_with_mode_and_taint(
        "taint_unsan_fail",
        &unsan_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
        Some(&custom_taint),
    )?;
    assert!(
        bad_taint
            .diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION),
        "expected E_TAINT_RETURN_VIOLATION when sanitize removed"
    );
    Ok(())
}
