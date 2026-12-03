//! Lossless `parse(format(ast)) == ast` round-trip tests covering every L0–L2+
//! construct and known precedence/formatter edge cases.

mod eq_decl;
mod eq_expr;
mod eq_ty_pat;

use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast::{Decl, Expr};
use zed_syntax::format::{format_expr, format_module, format_pat, format_stmt, format_type};
use zed_syntax::parser::{parse_expr, parse_module, parse_pat, parse_type};

use eq_decl::decl_eq;
use eq_expr::expr_eq;
use eq_ty_pat::{pat_eq, ty_eq};

fn assert_module_roundtrip(src: &str) {
    let mut interner = Interner::new();
    let out1 = parse_module(FileId(0), src, &mut interner);
    assert!(
        out1.errors.is_empty(),
        "parse1 errors for:\n{src}\n{:?}",
        out1.errors
    );
    let formatted = format_module(&out1.arena, &interner, &out1.top_decls);
    let out2 = parse_module(FileId(1), &formatted, &mut interner);
    assert!(
        out2.errors.is_empty(),
        "parse2 errors for formatted:\n{formatted}\n{:?}",
        out2.errors
    );
    assert_eq!(out1.top_decls.len(), out2.top_decls.len());
    for (&d1, &d2) in out1.top_decls.iter().zip(&out2.top_decls) {
        assert!(
            decl_eq(&out1.arena, d1, &out2.arena, d2),
            "AST mismatch!\nORIG:\n{src}\nFMT:\n{formatted}"
        );
    }
    let formatted2 = format_module(&out2.arena, &interner, &out2.top_decls);
    assert_eq!(formatted, formatted2, "formatter is not idempotent!");
}

#[test]
fn roundtrip_full_l0_to_l2_module_and_formatter_edge_cases() {
    let src = r#"
import std.math;
import geo.point as pt @hash("sha256:abc");
import geo.pin as p2 @blake3("def");
import collections.map.{get, insert};

local struct Pair(positional A, B) {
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
local type Option(positional T) = T | #none;
type FnTy = (positional x: int, y: f64) ->? (int & !0) \ #err(String);
type Shapes = ([int], (int,), (), { x: -1, y: 0.5r, z: -1.5f32, b: true, s: "hi", a: #_, u: _ });

local top_val: int = 42;
add(positional x: int, y: int = 1) -> int = x + y test { (1, 2) -> 3, (0, 0) -> 0 }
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
  val = lookup(m) else #notFound -> 0 else (#a | #b) -> 1 else 2;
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
        "(if c { 1 }) else { 2 }",
        "(if a { 1 } else if b { 2 }) else { 3 }",
        "(a + if c { b }) else { d }",
        "x else (if c { 1 }) else { 2 }",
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
        "y else ({ a: 1 }.a)",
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
        assert_module_roundtrip(&src);
    }
}
