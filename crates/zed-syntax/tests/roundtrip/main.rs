//! Lossless `parse(format(ast)) == ast` round-trip tests covering every L0–L2+
//! construct and known precedence/formatter edge cases.

mod eq_decl;
mod eq_expr;
mod eq_ty_pat;

use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{Decl, Expr, Pat, SortDir};
use zed_syntax::format::{
    format_expr, format_module_with_mode, format_pat, format_stmt, format_type,
};
use zed_syntax::parser::{parse_expr, parse_module, parse_module_with_mode, parse_pat, parse_type};

use eq_decl::decl_eq;
use eq_expr::expr_eq;
use eq_ty_pat::{pat_eq, ty_eq};

fn assert_module_roundtrip_with_mode(src: &str, mode: SyntaxMode) {
    let mut interner = Interner::new();
    let out1 = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(
        out1.errors.is_empty(),
        "parse1 ({mode:?}) errors for:\n{src}\n{:?}",
        out1.errors
    );
    let formatted = format_module_with_mode(&out1.arena, &interner, &out1.top_decls, mode);
    let out2 = parse_module_with_mode(FileId(1), &formatted, &mut interner, mode);
    assert!(
        out2.errors.is_empty(),
        "parse2 ({mode:?}) errors for formatted:\n{formatted}\n{:?}",
        out2.errors
    );
    assert_eq!(out1.top_decls.len(), out2.top_decls.len());
    for (&d1, &d2) in out1.top_decls.iter().zip(&out2.top_decls) {
        assert!(
            decl_eq(&out1.arena, d1, &out2.arena, d2),
            "AST mismatch!\nORIG:\n{src}\nFMT:\n{formatted}"
        );
    }
    let formatted2 = format_module_with_mode(&out2.arena, &interner, &out2.top_decls, mode);
    assert_eq!(formatted, formatted2, "formatter is not idempotent!");
}

fn assert_module_roundtrip(src: &str) {
    assert_module_roundtrip_with_mode(src, SyntaxMode::Legacy);
}

#[test]
fn roundtrip_full_l0_to_l2_module_and_formatter_edge_cases() {
    let src = r#"
import std.math;
import geo.point as pt @hash("sha256:abc");
import geo.pin as p2 @blake3("def");
import collections.map.{get, insert};

local struct Pair(A, B) {
  import Base,
  import Box(A),
  local first: A,
  second: B = 0,
}

struct Plain { x: int }

type Byte = int[0..=255];
type WildHi = int[0..=_];
type No = false;
type MapTy = Map(int, String);
local type Option(T) = T | #none;
type FnTy = (x: int, y: f64) ->? (int & !0) \ #err(String);
type Shapes = ([int], (int,), (), { x: -1, y: 0.5r, z: -1.5f32, b: true, s: "hi", a: #_, u: _ });

local top_val: int = 42;
add(x: int, y: int = 1) -> int = x + y test { (1, 2) -> 3, (0, 0) -> 0 }
double(x: int) -> int {
  x + x
} test { 2 -> 4 }

Point.norm -> f64 {
  let d: f64 = (this.x ^ 2 + this.y ^ 2);
  a, _ = (d, this?.z);
  m.stdout <- a::units;
  local helper(v) = v * 2;
  ({ k: 1 }.k);
  side_effect(0.5r, 1.5, true, false, #ok);
  return helper(a), d;
}

local Point.scale(k: f64) = this with { x = this.x * k, c.y = this.y * k };

main::out <- [1, 2, 3].map(x -> x + 1);
({ a: 1 } ~combine~ k);
if flag {
  inner: int = 1;
  inner
};
if ({ x = 1; x } ~cmp~ 2) {
  y = x[(a in s) ~f~ 1];
  z = (-x) ^ 2 + -(x ^ 2) + (a ^ b) ^ c + a ^ b ^ c;
  w = (a || b) && (c == d) && (e != f) && (g < h) && (i <= j) && (k > l) && (m >= n);
  r = (p not in q) || (u is int | f64) || (v is not #none);
  t = (a + b) * (c - d) div e mod f ++ (0..<10) ++ (0..=9) ++ (1..);
  rec = { f: x -> x + 1, a: };
  empty = {};
  call_res = fn_call(1, label: 2, pun:);
  m = match call_res {
    _ -> 0,
    -1 -> 1,
    -0.5r -> 2,
    0.5r -> 2,
    -1.5 -> 3,
    1.5 -> 3,
    "ok" -> 4,
    true -> 5,
    false -> 5,
    #ok -> 6,
    #err(msg) -> msg,
    #syntax(pos: p, code:) -> p,
    Point(x: px, y:) where px > 0 -> px,
    (pa, pb) -> pa,
    (single,) -> single,
    [h, ..rest] -> h,
    [..all] -> all,
    [] -> 0,
    { k: kv, v: } -> kv,
    (#a | #b) -> 7,
    (n is int | f64) -> n,
    (is bool) -> 8,
    (0..=9) -> 9,
    (0..<10) -> 10,
    (0..) -> 11,
  };
  val = lookup(m) else #notFound -> 0 else (#a | #b) -> 1 else _ -> 2;
  val
} else if !flag {
  (1,)
} else {
  ()
};
"#;
    assert_module_roundtrip(src);
}

#[test]
fn roundtrip_standalone_expr_type_pat_and_stmt() {
    let mut interner = Interner::new();

    for ty_src in [
        "int[0..=255]",
        "int[_..<n + 1]",
        "int[1..]",
        "(int | f64) -> bool",
        "() -> int",
        "((A, B)) -> C",
        "(()) -> C",
        "(A,) -> C",
        "((A,)) -> C",
        "(A, B) -> C",
        "(A -> B) -> C",
        "A -> B ->? C",
        "!(A | B)",
        "A & (B | C)",
        "A \\ B \\ C",
        "A \\ (B \\ C)",
        "(A | B) \\ C",
        "(A & B) \\ C",
        "(A \\ B) | C",
        "(A \\ B) & C",
        "Cell(X: int)",
        "[bool; 2]",
        "[f64; m: 3, n: 4]",
        "[int; _]",
        "0 .. 10 -> int",
        "K .. K -> V",
        "(int | bool) .. int -> int",
        "(int & !0) .. int -> int",
        "(int \\ 0) .. int -> int",
        "(..)",
        "(..) -> int",
        "#err(..)",
        "{..}",
        "A -> A for A in int | f64",
        "(A -> A for A in int) -> bool",
        "(A -> A for A in int, bool)",
        "(A -> A for A in int, B in bool, f64)",
        "{ f: A -> A for A in int, g: bool }",
        "Box(A -> A for A in int, bool)",
        "(x: A -> A for A in int, y: bool) -> int",
        "(A for A in int) for B in bool",
    ] {
        let (a1, t1, e1) = parse_type(FileId(0), ty_src, &mut interner);
        assert!(e1.is_empty(), "errors parsing `{ty_src}`: {e1:?}");
        let s = format_type(&a1, &interner, t1);
        let (a2, t2, e2) = parse_type(FileId(1), &s, &mut interner);
        assert!(e2.is_empty(), "errors reparsing `{s}`: {e2:?}");
        assert!(ty_eq(&a1, t1, &a2, t2), "`{ty_src}` -> `{s}`");
    }

    for expr_src in [
        "x[(a in s) ~f~ 1]",
        "{ a: 1 } ~f~ k",
        "if (a ~f~ { x = 1; x }) { 1 } else { 0 }",
        "(if c { 1 }) else #err -> 0",
        "(if c { 1 }) else _ -> { 2 }",
        "(if a { 1 } else if b { 2 }) else _ -> { 3 }",
        "(a + if c { b }) else _ -> { d }",
        "x else _ -> (if c { 1 }) else _ -> { 2 }",
        "(a.f)(x)",
        "p with { x = 1 }.x",
        "(a, b) -> a + b",
        "() -> 42",
        "a >< b",
        "xs >< (f + 1)",
        "2^3^4",
        "p ~scale~ (k * 2)",
        "(-p) ~plus~ v",
        "p ~plus~ -1",
        "p ~plus~ (-v)",
        "(!a) ~xor~ (!b)",
        "x -> ({ a: 1 }.a)",
        "x -> ({ y = 1; y } + 1)",
        "(x -> ({ y = 1; y } + 1)) + 2",
        "match v { _ -> ({ a: 1 }.a) }",
        "y else #err -> ({ a: 1 }.a)",
        "y else _ -> ({ a: 1 }.a)",
        // Nested tuple-destructuring lambda params & `asc`/`desc` `SortArg` (`R3-CORPUS-SYNTAX`):
        "((s, b), x) -> (s + x, max(b, s + x))",
        "((a, b)) -> a * b",
        "((s1, b1), (s2, b2)) -> (s1 + s2, max(b1, s1 + b2))",
        "(((a, b), c), d) -> a + b + c + d",
        "((a, (b, _)), c) -> a + b + c",
        "((a, b): (int, int), x: int) -> a + b + x",
        "((a, b,)) -> a + b",
        "(((a, b)) -> a * b) + 1",
        "es.sort(desc e -> e.score, asc e -> e.name).take(3)",
        "xs.sort(desc)",
        "xs.sort(asc)",
        "xs.sort(desc, asc)",
        "xs.sort(desc key_fn)",
        "xs.sort(desc ((a, b)) -> a + b)",
        "sort(asc x -> x, desc)",
        "es*.sort(desc)",
        "xs with order(asc k -> k)",
    ] {
        let (a1, x1, e1) = parse_expr(FileId(0), expr_src, &mut interner);
        assert!(e1.is_empty(), "errors parsing `{expr_src}`: {e1:?}");
        let s = format_expr(&a1, &interner, x1);
        let (a2, x2, e2) = parse_expr(FileId(1), &s, &mut interner);
        assert!(e2.is_empty(), "errors reparsing `{s}`: {e2:?}");
        assert!(expr_eq(&a1, x1, &a2, x2), "`{expr_src}` -> `{s}`");
    }

    for pat_src in [
        "(#a | #b)",
        "(n is int | f64)",
        "(0..=255)",
        "#p(0..=9)",
        "#some(n is int)",
        "#x(#a | #b)",
        "[a, b, ..rest]",
        "#err(pos: p, code:)",
    ] {
        let (a1, p1, e1) = parse_pat(FileId(0), pat_src, &mut interner);
        assert!(e1.is_empty(), "errors parsing `{pat_src}`: {e1:?}");
        let s = format_pat(&a1, &interner, p1);
        let (a2, p2, e2) = parse_pat(FileId(1), &s, &mut interner);
        assert!(e2.is_empty(), "errors reparsing `{s}`: {e2:?}");
        assert!(pat_eq(&a1, p1, &a2, p2), "`{pat_src}` -> `{s}`");
    }

    let out = parse_module(FileId(0), "f() { x = 1; return x; }", &mut interner);
    assert!(out.errors.is_empty());
    let decl = out.arena.decl(out.top_decls[0]).unwrap();
    assert!(matches!(decl, Decl::Function { .. }));
    if let Decl::Function { body, .. } = decl {
        let block = out.arena.expr(*body).unwrap();
        assert!(matches!(block, Expr::Block { .. }));
        if let Expr::Block { stmts, .. } = block {
            assert_eq!(format_stmt(&out.arena, &interner, stmts[0]), "x = 1;");
            assert_eq!(format_stmt(&out.arena, &interner, stmts[1]), "return x;");
        }
    }
}

#[test]
fn roundtrip_r1_annotations_for_opfunc_signatures_and_real_corpus_files() {
    let r1_src = r#"
@checked;
@unit_meta(version: 1);

@checked
@ensure(x >= 0)
@invariant(x <= 255)
clamp(x: int) -> int[0..=255] = if x < 0 { 0 } else if x > 255 { 255 } else { x };

type UnitFloat = f64[0.0..=1.0];
type SymFloat = f32[-1.0f32..=1.0f32];
port_sig: int -> bool;
local helper_sig: (int, int) -> int;

r1_showcase(xs: [int], ys: [int]) {
  s = xs >< (+);
  p = xs >< (*);
  eq = (==);
  q = (div);
  c = (++);
  err_val = #err(pos: 1, msg: "bad");
  pt_val = #point(1, 2);
  pairs = for i -> x in xs, _ -> y in ys where x > 0 { x + y + i };
  range_vals = for n in 1..=10 { n * 2 };
  local inner_sig: f64[0.0..=1.0];
  @inline
  local sq(v: int) = v * v;
  return sq(s), p, eq, q, c, err_val, pt_val, pairs, range_vals;
}
"#;
    assert_module_roundtrip(r1_src);

    // Real corpus programs (L3/L4) must parse with ZERO errors and round-trip losslessly!
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    for rel in [
        "01-word-count.zed",
        "02-histogram.zed",
        "09-canonical-equal.zed",
        "21-stats-module/main.zed",
        "21-stats-module/stats.zed",
    ] {
        let src = fs::read_to_string(corpus_dir.join(rel)).unwrap();
        assert_module_roundtrip_with_mode(&src, SyntaxMode::DotAssign);
    }
}

#[test]
fn roundtrip_and_validate_tuple_params_sort_args_and_all_21_r3_r4_corpus_files() {
    // 1. Module-level `TupleParam` on functions, methods, nested block fns, and `SortArg` on annotations.
    let mod_src = r#"
@order(desc x);
@meta(asc, desc k -> k)
add_pair((a, b): (int, int), c: int) -> int = a + b + c;
struct S { v: int }
S.combine((a, (b, _)), d: int) -> int {
  local inner((x, y)) { x + y }
  blk = {
    nested((x, (y, _)): (int, (int, int)), z: int = 1) { x + y + z }
    nested((a, (b, 0)), d)
  };
  inner((a, b)) + blk + this.v
}
run(es: [int]) = es.sort(desc e -> e, asc e -> -e).map(((a, b)) -> a * b);
"#;
    assert_module_roundtrip(mod_src);

    // 2. Non-vacuous AST side-table verification for `SortDir` and tuple-param `PatId`.
    let mut interner = Interner::new();
    let (a_sort, e_sort, errs) = parse_expr(
        FileId(0),
        "es.sort(desc e -> e.score, asc e -> e.name, desc)",
        &mut interner,
    );
    assert!(errs.is_empty(), "sort parse errors: {errs:?}");
    assert_eq!(a_sort.call_arg_sort_dir(e_sort, 0), Some(SortDir::Desc));
    assert_eq!(a_sort.call_arg_sort_dir(e_sort, 1), Some(SortDir::Asc));
    assert_eq!(a_sort.call_arg_sort_dir(e_sort, 2), Some(SortDir::Desc));
    assert_eq!(a_sort.call_arg_sort_dir(e_sort, 3), None);
    assert_eq!(
        format_expr(&a_sort, &interner, e_sort),
        "es.sort(desc e -> e.score, asc e -> e.name, desc)"
    );

    let (a_lam, e_lam, errs) =
        parse_expr(FileId(0), "(((a, b), _), x) -> a + b + x", &mut interner);
    assert!(errs.is_empty(), "nested tuple lambda errors: {errs:?}");
    let p0 = a_lam
        .expr_param_pat(e_lam, 0)
        .expect("param 0 must record tuple PatId");
    assert!(a_lam.expr_param_pat(e_lam, 1).is_none());
    assert!(matches!(a_lam.pat(p0), Some(Pat::Tuple(v)) if v.len() == 2));
    assert_eq!(
        format_expr(&a_lam, &interner, e_lam),
        "(((a, b), _), x) -> a + b + x"
    );

    let out_decl = parse_module(
        FileId(0),
        "f((a, b): (int, int)) -> int = a + b;\n",
        &mut interner,
    );
    assert!(out_decl.errors.is_empty());
    assert!(
        out_decl
            .arena
            .decl_param_pat(out_decl.top_decls[0], 0)
            .is_some()
    );

    // 3. Negative controls: invalid tuple params, invalid sort args, bare lambda in body, deep nesting.
    for bad_expr in [
        "((a)) -> a",
        "((a,)) -> a",
        "(()) -> 1",
        "(positional (a, b)) -> a",
        "((a, b) = (1, 2)) -> a",
        "((1, 2)) -> 3",
        "((a + b), c) -> c",
        "xs.sort(desc desc)",
        "xs.sort(desc: 1)",
        "xs.sort(asc x: 1)",
        "desc",
        "asc",
    ] {
        let (_, _, bad_errs) = parse_expr(FileId(0), bad_expr, &mut interner);
        assert!(
            !bad_errs.is_empty(),
            "expected syntax error for `{bad_expr}`"
        );
    }
    assert_module_roundtrip("f() -> int {\n  g(x = 1) -> int { x }\n  g()\n}");
    for bad_body in [
        "f() { ((a, b)) -> a + b }",
        "f() { ((a, (b, _)): (int, (int, int)), c: int = 1) -> a + b + c }",
        "f() { ((a)) -> a }",
        "f() { (((a), b)) -> a }",
        "f() { ((1, 2)) -> 3 }",
        "f() { ((a, b) = (1, 2)) -> a }",
        "f() { g((a, b) = (1, 2)) { a } }",
        "f() { ((a, b) + 1) -> a }",
        "f() { ((a b)) -> a }",
        "f() { g(x) -> (int",
        "f() { g(x) -> Box(int",
        "f() { g(x) -> int",
    ] {
        let body_bare = parse_module(FileId(0), bad_body, &mut interner);
        assert!(
            !body_bare.errors.is_empty(),
            "expected syntax error in body block for `{bad_body}`"
        );
    }
    let body_bare = parse_module(FileId(0), "f() { ((a, b)) -> a + b }", &mut interner);
    assert!(
        body_bare
            .errors
            .iter()
            .any(|e| matches!(e, zed_syntax::SyntaxError::DisplayInBody { .. })),
        "bare tuple-param lambda in body block must emit DisplayInBody, got {:?}",
        body_bare.errors
    );
    // Error recovery inside malformed tuple params followed by valid trailing params.
    let (_, _, rec_errs) = parse_expr(FileId(0), "((a), (1, 2), (x, y)) -> x + y", &mut interner);
    assert!(!rec_errs.is_empty());
    let mut deep = "a, b".to_owned();
    for _ in 0..400 {
        deep = format!("({deep}), c");
    }
    let (_, _, deep_errs) = parse_expr(FileId(0), &format!("(({deep})) -> a"), &mut interner);
    assert!(
        deep_errs
            .iter()
            .any(|e| matches!(e, zed_syntax::SyntaxError::NestingTooDeep { .. })),
        "deeply nested tuple params must fail closed with NestingTooDeep, got {deep_errs:?}"
    );

    // 4. ALL 21/31 R3 (11) + R4 (10) corpus programs on disk parse with 0 errors and round-trip!
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    let manifest = zed_syntax::corpus::load_corpus(&corpus_dir).expect("load corpus manifest");
    let r3_r4_nums: &[u8] = &[
        1, 2, 3, 4, 5, 6, 8, 9, 11, 12, 13, 19, 21, 22, 23, 24, 25, 26, 27, 28, 31,
    ];
    assert_eq!(r3_r4_nums.len(), 21);
    let mut checked_files = 0usize;
    for &num in r3_r4_nums {
        let entry = manifest
            .entries
            .iter()
            .find(|e| e.number == num)
            .expect("corpus entry exists");
        for path in entry.layout.all_source_files() {
            let src = fs::read_to_string(path).expect("read corpus source");
            assert_module_roundtrip_with_mode(&src, SyntaxMode::DotAssign);
            checked_files += 1;
        }
    }
    assert!(
        checked_files >= 24,
        "expected >= 24 .zed files across 21 R3+R4 corpus entries (incl. multi-unit packages), checked {checked_files}"
    );
}

#[test]
fn roundtrip_type_facets_and_all_6_new_r5_corpus_files() {
    // 1. Single, chained, parenthesized-merge, bounded, and nested `TypeFacet` forms.
    let facet_src = r#"
type Meters = f64 with units("m");
type CleanSpeed = f64 with units("m/s") with taint(#clean);
type MergedFacet = (int with units("m")) with taint(#clean);
type BoundedFacet = A with units("m") for A in f64;
type NestedFacet = (int with taint(#clean)) | bool;
f(xs: [int] with bound(16)) -> int with taint(#clean) {
  moves: int ->? Utf8String ->? int with reducer((+));
  loop {
    initial acc: int = 0 with carryForward;
    acc' = acc + 1;
    until acc' > 2;
  };
  0
}
"#;
    assert_module_roundtrip(facet_src);

    // Non-vacuous side-table check on `parse_type` for chained + parenthesized-merged facets.
    let mut interner = Interner::new();
    let (a1, t1, e1) = zed_syntax::parse_type(
        FileId(0),
        "(int with units(\"m\")) with taint(#clean)",
        &mut interner,
    );
    assert!(e1.is_empty(), "parse_type errors: {e1:?}");
    assert_eq!(a1.type_facets(t1).map(|fs| fs.len()), Some(2));
    assert_eq!(
        zed_syntax::format_type(&a1, &interner, t1),
        "int with units(\"m\") with taint(#clean)"
    );

    // Negative control: `with 123()` is NOT a valid `TypeFacet` (`Ident` required after `with`).
    let bad = parse_module(FileId(0), "x: int with 123();\n", &mut interner);
    assert!(!bad.errors.is_empty());

    // 2. All 6 new R5 core corpus programs (#14, #15, #16, #17, #18, #29) + #20 taint parse & round-trip!
    let corpus_dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/corpus");
    for rel in [
        "14-clustering.zed",
        "15-spreadsheet.zed",
        "16-game-tick.zed",
        "17-sensor-pipeline.zed",
        "18-socket-wordfreq.zed",
        "20-taint.zed",
        "29-late-dedup.zed",
    ] {
        let read_res = fs::read_to_string(corpus_dir.join(rel));
        assert!(read_res.is_ok(), "failed to read {rel}: {read_res:?}");
        if let Ok(src) = read_res {
            assert_module_roundtrip_with_mode(&src, SyntaxMode::DotAssign);
        }
    }
}

#[test]
fn roundtrip_r6_single_binding_and_exposed_record_blocks() {
    let block_mod = r#"
single_expr = { a = 1 };
single_local = { local a = 1 };
single_typed = { a: int = 1 };
single_destr = { a, b = (1, 2) };
single_wild = { _ = side() };
multi_rec = { a = 1; b = 2; };
masked_expr = { local tmp = 1; tmp + 2 };
masked_rec = { local tmp = 1; a = tmp; b = tmp + 1; };
branch_single = if (c) { a = 1 } else { a = 2 };
branch_multi = if (c) { a = 1; b = 2; } else { a = 2; b = 10; };
branch_nested = if (c1) { if (c2) { a = 1 } else { a = 2 } } else if (c3) { a = 3 } else { a = 4 };
head_single = if ({ a = 1 }.a == 1) { b = 2 } else { b = 3 };
match_blocks = match v { 0 -> { a = 1 }, 1 -> { local a = 2 }, _ -> { a = 3; b = 4; } };
loop_single = loop { a = 1 };
for_single = for x in xs { a = x };
lam_single = x -> { a = x };
lam_field = x -> ({ a = x }.a);
else_single = e else #err -> { a = 0 };
f() { a = 1 }
g() { local a = 1 }
({ a = 1 });
"#;
    assert_module_roundtrip(block_mod);
}
