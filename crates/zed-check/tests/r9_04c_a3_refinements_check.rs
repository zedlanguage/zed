//! End-to-end `zed-check` semantic verification for all 4 documented
//! refinement-type surface forms (`R9-04c` Bucket `A3`), covering positive,
//! negative, subtyping, alias, struct, punned-arg, `with`, early-return,
//! contradictory-intersection, const-bracket, and `DotAssign` cases.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::{
    CheckConfig, E_WHERE_INVALID_PREDICATE, E_WHERE_REFINEMENT_UNPROVED, TypedUnit,
    check_unit_with_config, standard_prelude_with_collections,
};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;
use zed_types::format_type;

const E_INVALID_RANGE: &str = "E_INVALID_RANGE";
type TestRes = Result<(), Box<dyn Error>>;

fn check_with(src: &str, cfg: CheckConfig) -> (TypedUnit, Interner) {
    let mut interner = Interner::new();
    let prelude = standard_prelude_with_collections(&mut interner);
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, cfg.syntax_mode());
    assert!(
        parsed.errors.is_empty(),
        "parse failed on `{src}`: {:?}",
        parsed.errors
    );
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve failed on `{src}`: {:?}",
        resolved.errors
    );
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
        cfg,
    );
    (typed, interner)
}

fn assert_ok_mode(src: &str, cfg: CheckConfig) {
    let (typed, _) = check_with(src, cfg);
    assert!(
        !typed.has_errors(),
        "[{:?}] expected OK on `{src}`, got: {:?}",
        cfg.syntax_mode(),
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
}

fn assert_ok(src: &str) {
    for cfg in [CheckConfig::UNIFORM_BLOCKS, CheckConfig::DOT_ASSIGN] {
        assert_ok_mode(src, cfg);
    }
}

fn assert_err_code_mode(src: &str, code: &str, cfg: CheckConfig) {
    let (typed, _) = check_with(src, cfg);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&code),
        "[{:?}] expected `{code}` on `{src}`, got: {:?}",
        cfg.syntax_mode(),
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
}

fn assert_err_code(src: &str, code: &str) {
    assert_err_code_mode(src, code, CheckConfig::UNIFORM_BLOCKS);
}

#[test]
fn form1_open_and_named_comparison_bounds_accept_valid_and_reject_invalid() -> TestRes {
    assert_ok(
        r#"
struct Point { x: f64, y: f64 }
struct Circle { center: Point, r: f64[> 0.0] }
struct Rect { w: f64[> 0.0], h: f64[> 0.0] }
type Shape = Circle | Rect;
a: f64[> 0.0] = 1.5;
b: f64[>= 0.0] = 0.0;
c: f64[< 1.0] = 0.5;
d: f64[<= 1.0] = 1.0;
e: f64[x > 0.0] = 2.0;
u: f64[> 0.0, < 1.0] = 0.25;
p: int[> 0] = 42;
q: int[<= 5] = 5;
r: int[x <= 5] = -3;
z: int[== 7] = 7;
widen_f(x: f64[> 0.0]) -> f64 = x;
widen_i(x: int[> 0]) -> int = x;
mk_circle() -> Shape = Circle(center: Point(x: 0.0, y: 0.0), r: 3.0);
"#,
    );
    assert_err_code("x: f64[> 0.0] = 0.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[> 0.0] = -1.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[>= 0.0] = -0.1;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[< 1.0] = 1.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[<= 1.0] = 1.5;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: int[> 0] = 0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: int[<= 5] = 6;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: int[x <= 5] = 6;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: int[== 7] = 8;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: Utf8String[> 0] = \"a\";\n", E_INVALID_RANGE);
    assert_err_code("x: u8[< 0] = 0;\n", E_INVALID_RANGE);
    assert_err_code("x: f64[> 2.0, < 1.0] = 1.5;\n", E_INVALID_RANGE);
    assert_err_code("f(n: int) -> int[> n] = 1;\n", E_INVALID_RANGE);
    assert_err_code("f(x: f64) -> f64[> x] = 1.0;\n", E_INVALID_RANGE);
    Ok(())
}

#[test]
fn form2_semantic_finite_float_class_enforces_finiteness_and_prints_cleanly() -> TestRes {
    assert_ok(
        r#"
a: f64[finite] = 1.5;
b: f64[finite] = 0.0;
c: f64[finite] = -0.0;
d: f32[finite] = 2.5f32;
e: f16[finite] = 1.0f16;
g: bf16[finite] = 1.0bf16;
widen64(x: f64[finite]) -> f64 = x;
widen32(x: f32[finite]) -> f32 = x;
unit_is_fin(x: f64[0.0..=1.0]) -> f64[finite] = x;
pos_fin: f64[> 0.0, finite] = 3.25;
"#,
    );
    assert_err_code("f(x: f64) -> f64[finite] = x;\n", "E_RETURN_TYPE_MISMATCH");
    assert_err_code("f(x: f32) -> f32[finite] = x;\n", "E_RETURN_TYPE_MISMATCH");
    assert_err_code("x: f64[finite] = 0.0 / 0.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[finite] = 1.0 / 0.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("x: f64[finite] = -1.0 / 0.0;\n", "E_TYPE_MISMATCH");
    assert_err_code(
        "f(x: f64[> 0.0]) -> f64[finite] = x;\n",
        "E_RETURN_TYPE_MISMATCH",
    );
    assert_err_code("x: int[finite] = 1;\n", E_INVALID_RANGE);
    assert_err_code("x: Utf8String[finite] = \"a\";\n", E_INVALID_RANGE);
    assert_err_code("x: f64[bogus] = 1.0;\n", E_INVALID_RANGE);
    assert_err_code("x: (f64 \\ f64[_..])[finite] = 1.0;\n", E_INVALID_RANGE);
    let (typed, interner) = check_with("x: f64[finite] = 1.5;\n", CheckConfig::UNIFORM_BLOCKS);
    assert!(!typed.has_errors());
    let printed: Vec<String> = typed
        .def_types
        .iter()
        .map(|(_, &ty)| format_type(&typed.arena, &interner, ty))
        .collect();
    assert!(
        printed.iter().any(|s| s == "f64[finite]"),
        "expected `f64[finite]` in {printed:?}"
    );
    Ok(())
}

#[test]
fn form3_measure_refinements_accept_valid_and_reject_len_violations() -> TestRes {
    assert_ok(
        r#"
type Short = Utf8String[len 1..=80];
s1: Short = "hello";
s2: Utf8String[len > 0] = "ok";
a1: [int][len 1..=16] = [1, 2, 3];
a2: [int][len > 0] = [9];
b1: Bytes[len 0..=64] = Bytes();
b2: Bytes[len 1..=4] = Bytes(1, 2);
b3: Bytes[len 1..=4] = Bytes(65, 66);
st: Set(int)[card 1..=4] = { 1, 2 };
mp: Map(Utf8String, int)[card > 0] = { "a" -> 1 };
r1: rat[num 0.., den 1..=16] = 0.5r;
r2: rat[num 0.., den 1..=16] = 3;
widen_s(s: Utf8String[len 1..=10]) -> Utf8String[len 1..=80] = s;
widen_arr(xs: [int][len 1..=16]) -> [int] = xs;
"#,
    );
    assert_err_code(
        "type Short = Utf8String[len 1..=80];\ns: Short = \"\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "s: Utf8String[len 1..=80] = \"\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "s: Utf8String[len 1..=3] = \"abcd\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "s: Utf8String[len > 0] = \"\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "f(s: Utf8String) -> Utf8String[len > 0] = s;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "f(s: Utf8String[len 1..=80]) -> Utf8String[len 1..=10] = s;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code("xs: [int][len 1..=16] = [];\n", "E_TYPE_MISMATCH");
    assert_err_code("xs: [int][len 1..=2] = [1, 2, 3];\n", "E_TYPE_MISMATCH");
    assert_err_code(
        "b: Bytes[len 1..=4] = Bytes();\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "b: Bytes[len 1..=2] = Bytes(1, 2, 3);\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    Ok(())
}

#[test]
fn form3_measure_refinements_reject_card_rat_and_invalid_bounds() -> TestRes {
    assert_err_code(
        "st: Set(int)[card > 0] = {};\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "st: Set(int)[card <= 1] = { 1, 2 };\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "r: rat[num 0.., den 1..=16] = -0.5r;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "r: rat[num 0.., den 1..=16] = 0.01r;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code("x: int[len > 0] = 1;\n", E_INVALID_RANGE);
    assert_err_code("x: int[card > 0] = 1;\n", E_INVALID_RANGE);
    assert_err_code("x: int[num > 0] = 1;\n", E_INVALID_RANGE);
    assert_err_code("x: f64[den 1..=16] = 1.0;\n", E_INVALID_RANGE);
    assert_err_code("s: Utf8String[len < 0] = \"a\";\n", E_INVALID_RANGE);
    assert_err_code("r: rat[den <= 0] = 1r;\n", E_INVALID_RANGE);
    assert_err_code("xs: [int][len 5..=1] = [];\n", E_INVALID_RANGE);
    assert_err_code(
        "f(n: int) -> Utf8String[len > n] = \"a\";\n",
        E_INVALID_RANGE,
    );
    Ok(())
}

#[test]
fn form4_parenthesized_where_refinements_accept_transparent_and_opaque() -> TestRes {
    assert_ok(
        r#"
type Even = (x: int where x mod 2 == 0);
type RawLine = (s: Utf8String where !s.contains("\n"));
type Line = (s: Utf8String where !s.contains("\n") && !s.contains("\r"));
type Tagged = (s: Utf8String where s.startsWith("ok") && s.endsWith("!") && !s.isEmpty() && s.len > 2);
type SmallInRange = (x: int where x in 1..=5);
type Picked = (x: int where x in { 2, 4, 6 });
struct Doc { line: RawLine = "default" }
e1: Even = 4;
e2: Even = -6;
l1: RawLine = "hello world";
l2: Line = "clean line";
t1: Tagged = "ok_yes!";
r1: SmallInRange = 3;
k1: Picked = 4;
mk_line() -> RawLine = "from_fn";
use_line(s: RawLine) -> Utf8String = s;
id_line(s: RawLine) -> RawLine = s;
"#,
    );
    assert_ok_mode(
        r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
struct Doc { line: RawLine = "default" }
mk_line() -> RawLine = "from_fn";
id_line(s: RawLine) -> RawLine = s;
local_use() -> RawLine {
  local x: RawLine = mk_line();
  local d = Doc(line: x);
  id_line(d.line)
}
"#,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert_ok_mode(
        r#"
type RawLine = (s: Utf8String where !s.contains("\n"));
struct Doc { line: RawLine = "default" }
mk_line() -> RawLine = "from_fn";
id_line(s: RawLine) -> RawLine = s;
local_use() -> RawLine {
  x: RawLine = mk_line();
  d = Doc(line: x);
  id_line(d.line)
}
"#,
        CheckConfig::DOT_ASSIGN,
    );
    Ok(())
}

#[test]
fn form4_parenthesized_where_refinements_reject_violations_and_invalid_preds() -> TestRes {
    assert_err_code(
        "type Even = (x: int where x mod 2 == 0);\ne: Even = 3;\n",
        "E_TYPE_MISMATCH",
    );
    assert_err_code(
        "type Even = (x: int where x mod 2 == 0);\nf(x: int) -> Even = x;\n",
        "E_RETURN_TYPE_MISMATCH",
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nl: RawLine = \"a\\nb\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nf(s: Utf8String) -> RawLine = s;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nuse_l(s: RawLine) -> Utf8String = s;\nbad = use_l(\"a\\nb\");\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nstruct Doc { line: RawLine }\nbad = Doc(line: \"a\\nb\");\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nstruct Doc { line: RawLine = \"a\\nb\" }\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nf() -> Utf8String { local x: RawLine = \"a\\nb\"; x }\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type Bad = (x: int where x + 1);\n",
        E_WHERE_INVALID_PREDICATE,
    );
    assert_err_code(
        "type Bad = (x: int where x mod 0 == 0);\n",
        E_WHERE_INVALID_PREDICATE,
    );
    assert_err_code(
        "type Bad = (s: Utf8String where !s.contains(123));\n",
        "E_TYPE_MISMATCH",
    );
    Ok(())
}

#[test]
fn edge_cases_float_precisions_measures_and_complex_predicates() -> TestRes {
    assert_ok(
        r#"
type Short = Utf8String[len 1..=80];
type Mixed = int[0..=10, > 2];
s_a: Short = "alpha";
s_b: Short = "beta";
m_ok: Mixed = 5;
f32_gt: f32[> 0.0f32] = 1.0f32;
f32_le: f32[<= 1.0f32] = 1.0f32;
f16_ge: f16[>= 0.0f16] = 0.0f16;
bf16_lt: bf16[< 2.0bf16] = 1.0bf16;
f64_eq0: f64[== 0.0] = 0.0;
f64_expr: f64[> 1.0 + 0.5] = 2.0;
arr_chain: [int][len 1..=10][len 2..=5] = [1, 2, 3];
str_lt: Utf8String[len < 5] = "abc";
str_le: Utf8String[len <= 3] = "abc";
str_ge: Utf8String[len >= 1] = "a";
str_eq: Utf8String[len == 3] = "xyz";
str_open_lo: Utf8String[len _..=4] = "hi";
str_below: Utf8String[len 1..<4] = "ab";
str_open_hi: Utf8String[len 1..] = "z";
rat_neg: rat[num -5..=0, den 1..=4] = -0.5r;
rat_neg_int: rat[num -5..=0] = -3;
widen_set(s: Set(int)[card 1..=2]) -> Set(int)[card 1..=4] = s;
widen_map(m: Map(Utf8String, int)[card 1..=2]) -> Map(Utf8String, int)[card >= 1] = m;
widen_rat(r: rat[num 1..=5, den 1..=4]) -> rat[num 0..=10, den 1..=16] = r;
trailing_where(x: int where true) -> int = x;
is_good_str(s: Utf8String) -> bool = true;
struct Pair { a: int, b: int }
struct Holder { v: int }
Holder.accept(s: Short) -> int = this.v;
type ComplexStr = (s: Utf8String where
  (s.startsWith("a") || s.endsWith("z")) && !s.isEmpty() && s.len == 4
  && s != "bad!" && s == "abcz" && ((s.len + 1 - 1) * 2 div 2 == 4)
  && (s.len mod 2 == 0) && (s.len != 0) && (s.len < 10)
  && (s.len <= 4) && (s.len > 1) && (s.len >= 4)
);
cs_ok: ComplexStr = "abcz";
type NotInPred = (x: int where x not in 1..=3 && x not in { 5, 6 } && x in 0..<10 && -x < 1);
type FloatPred = (x: f64 where x > 0.5 && x < 2.5);
type BoolPred = (b: bool where b || !b);
type AtomPred = (a: #ok | #err where a == #ok);
type IsPred = (x: int | Utf8String where x is int);
type FieldPred = (p: Pair where p.a > 0);
id_fn_pred(s: (t: Utf8String where is_good_str(t) && len(t) > 0)) -> Utf8String = s;
id_atom(a: AtomPred) -> AtomPred = a;
ni_ok: NotInPred = 4;
fp_ok: FloatPred = 1.5;
bp_ok: BoolPred = true;
ip_ok: IsPred = 7;
call_method_ok() -> int = Holder(v: 1).accept("ok");
"#,
    );
    Ok(())
}

#[test]
fn edge_cases_dot_assign_destruct_and_empty_merge_rejections() -> TestRes {
    assert_ok_mode(
        r#"
type Short = Utf8String[len 1..=80];
struct Box2 { a: int, b: int }
f(r: Box2) -> int { s: Short = "ok"; { a, b } = r; a + b + len(s) }
"#,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        "f(r: { a: int }) -> int {\n  { a, missing } = r;\n  a + missing\n}\n",
        "E_UNKNOWN_FIELD",
        CheckConfig::DOT_ASSIGN,
    );
    assert_ok_mode(
        "struct Pair2 { a: int, b: int }\nf(r: Pair2) -> int {\n  @checked { a, b } = r;\n  a + b\n}\n",
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code("x: int[> 1.5] = 2;\n", E_INVALID_RANGE);
    assert_err_code("x: f64[< -1.0][> 1.0] = 0.0;\n", E_INVALID_RANGE);
    assert_err_code("x: [int][len 1..=2][len 5..=6] = [];\n", E_INVALID_RANGE);
    assert_err_code(
        "x: Utf8String[len 1..=2][len 5..=6] = \"a\";\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "x: Set(int)[card 1..=2][card 5..=6] = {};\n",
        E_INVALID_RANGE,
    );
    assert_err_code("x: rat[num 1..=2][num 5..=6] = 1r;\n", E_INVALID_RANGE);
    assert_err_code("x: Utf8String[len 1..<1] = \"\";\n", E_INVALID_RANGE);
    assert_err_code("x: Utf8String[len > 1.5] = \"aa\";\n", E_INVALID_RANGE);
    assert_err_code(
        "f(m: Map(Utf8String, int)) -> Map(Utf8String, int)[card > 0] = m;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "f(r: rat) -> rat[num 0..] = r;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "f(r: rat) -> rat[den 1..=4] = r;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "f(s: Utf8String) -> Utf8String[len 1..=4] = s;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type NonEq = (s: Utf8String where s != \"bad\" && (s.startsWith(\"a\") || s.endsWith(\"z\")));\nx: NonEq = \"bad\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type BoolTrue = (b: bool where b || false);\nx: BoolTrue = false;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "struct Holder { v: int }\nHolder.accept(s: Utf8String[len 1..=2]) -> int = this.v;\nbad(h: Holder) -> int = h.accept(\"toolong\");\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    Ok(())
}

#[test]
fn edge_cases_opaque_const_eval_block_unwrap_and_fallbacks() -> TestRes {
    assert_ok(
        r#"
type OpaqueSq = (x: int where
  x * x == 4 && x + 1 - 1 == 2 && x div 2 == 1 && x mod 2 == 0
  && x != 0 && x < 10 && x <= 2 && x > 0 && x >= 2
);
sq_ok: OpaqueSq = 2;
type OpaqueNeg = (x: int where x * x == 4 && x < 0);
neg_ok: OpaqueNeg = -2;
blk_str() -> Utf8String[len 1..=4] { "ok" }
blk_set() -> Set(int)[card 1..=2] { { 1 } }
blk_rat() -> rat[num 1..=4] { 1r }
blk_line() -> (s: Utf8String where !s.contains("\n")) { "clean" }
from_never(x: Never) -> Utf8String[len 1..=4] = x;
type OpaqueIf = (x: int where if x > 0 { true } else { false });
type DivWhere = (x: f64 where (x / 2.0) > 0.0);
type InMap = (s: Utf8String where s in { "a" -> 1 });
id_if(x: OpaqueIf) -> int = x;
id_div(x: DivWhere) -> f64 = x;
id_in_map(s: InMap) -> Utf8String = s;
"#,
    );
    assert_err_code(
        "type OpaqueSq = (x: int where x * x == 4);\nx: OpaqueSq = 3;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type StrOrd = (s: Utf8String where s < \"z\");\nx: StrOrd = \"a\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "is_ok(s: Utf8String) -> bool = true;\nbad() -> (t: Utf8String where is_ok(t)) = \"x\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "struct Pair { a: int }\nx: (p: Pair where p.a > 0) = Pair(a: 1);\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "x: (s: Utf8String where s.byte_len > 0) = \"a\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "x: (s: Utf8String where s.slice(0, 1) == \"a\") = \"a\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "x: (s: Utf8String where (s == \"a\") == true) = \"a\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    Ok(())
}

#[test]
fn p0_1_punned_call_and_struct_ctor_args_enforce_refinements() -> TestRes {
    assert_err_code_mode(
        r#"
struct Line { s: (t: Utf8String where !t.contains("\n")) }
main() -> int { s = "a\nb"; _ = Line(s:); 0 }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
use_both(a: int, s: Utf8String[len 1..=10]) -> int = a + len(s);
main() -> int { a = 1; use_both(a:, s: "") }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
take_short(s: Utf8String[len 1..=10]) -> int = len(s);
main() -> int { s = ""; take_short(s:) }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
struct Holder { v: int }
Holder.accept(s: Utf8String[len 1..=2]) -> int = this.v;
main(h: Holder) -> int { s = "toolong"; h.accept(s:) }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_ok_mode(
        r#"
type RawLine = (t: Utf8String where !t.contains("\n"));
type Short = Utf8String[len 1..=10];
struct Line { s: RawLine }
struct Holder { v: int }
Holder.accept(s: Short) -> int = this.v + len(s);
use_both(a: int, s: Short) -> int = a + len(s);
main(h: Holder) -> int {
  l: RawLine = "clean";
  _ = Line(s: l);
  s: Short = "ok";
  a = 1;
  use_both(a:, s:) + h.accept(s:)
}
"#,
        CheckConfig::DOT_ASSIGN,
    );
    Ok(())
}

#[test]
fn p0_2_struct_field_provenance_blocks_forgery_and_tracks_with_updates() -> TestRes {
    assert_err_code(
        r#"
struct Raw { s: Utf8String }
struct Clean { s: Utf8String[len 1..=10] }
forge(r: Raw) -> Utf8String[len 1..=10] = r.s;
"#,
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        r#"
struct Raw { s: Utf8String }
struct Clean { s: Utf8String[len 1..=10] }
bad_struct(r: Raw) -> Clean = r;
"#,
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code_mode(
        r#"
struct Clean { s: Utf8String[len 1..=10], tag: int }
take_short(s: Utf8String[len 1..=10]) -> int = len(s);
bad_with() -> int { c = Clean(s: "ok", tag: 0); bad = c with { s = "" }; take_short(bad.s) }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
struct Clean { s: Utf8String[len 1..=10], tag: int }
bad_with_ann() -> Clean { c = Clean(s: "ok", tag: 0); c with { s = "" } }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
struct Clean { s: Utf8String[len 1..=10], tag: int }
struct Outer { inner: Clean }
take_short(s: Utf8String[len 1..=10]) -> int = len(s);
bad_nest() -> int { o = Outer(inner: Clean(s: "ok", tag: 0)); b = o with { inner.s = "" }; take_short(b.inner.s) }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code(
        "struct Clean { s: Utf8String[len 1..=10] }\nbad_rec: Clean = { s: \"\" };\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_ok_mode(
        r#"
type Short = Utf8String[len 1..=10];
struct Clean { s: Short, tag: int }
struct Outer { inner: Clean }
take_short(s: Short) -> int = len(s);
ok_proj(c: Clean) -> Short = c.s;
ok_nest(o: Outer) -> Short = o.inner.s;
ok_rec: Clean = { s: "ok", tag: 1 };
ok_with() -> int {
  c = Clean(s: "ok", tag: 0);
  g1: Clean = c with { s = "hi" };
  g2: Clean = c with { tag = 2 };
  s2: Short = "yes";
  g3: Clean = c with { s = s2 };
  o = Outer(inner: c);
  o1: Outer = o with { inner.s = "ok" };
  o2: Outer = o with { inner = g3 };
  take_short(g1.s) + take_short(g2.s) + take_short(g3.s) + take_short(o1.inner.s) + take_short(o2.inner.s)
}
"#,
        CheckConfig::DOT_ASSIGN,
    );
    Ok(())
}

#[test]
fn p0_3_early_return_statements_enforce_return_refinements() -> TestRes {
    assert_err_code(
        r#"
f(flag: bool) -> Utf8String[len 1..=10] {
  if flag { return ""; };
  "ok"
}
"#,
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code_mode(
        r#"
g() -> (s: Utf8String where !s.contains("\n")) {
  return "bad\nline";
}
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code(
        r#"
outer() -> int {
  local inner(flag: bool) -> Utf8String[len 1..=10] {
    if flag { return ""; };
    "ok"
  }
  len(inner(true))
}
"#,
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_ok(
        r#"
good_ret(flag: bool) -> Utf8String[len 1..=10] {
  if flag { return "yes"; };
  "ok"
}
good_lambda(flag: bool) -> Utf8String[len 1..=10] {
  if flag { return "fine"; };
  "ok"
}
"#,
    );
    assert_ok_mode(
        r#"
with_lambda() -> Utf8String[len 1..=10] {
  mk = () -> { return ""; };
  _ = mk();
  "ok"
}
"#,
        CheckConfig::DOT_ASSIGN,
    );
    Ok(())
}

#[test]
fn p0_4_contradictory_refinement_intersections_fail_closed() -> TestRes {
    assert_err_code(
        "type Short = Utf8String[len 1..=2];\ntype Clash = (s: Short where s.len >= 5);\n",
        E_INVALID_RANGE,
    );
    let (clash_unit, _) = check_with(
        "type Short = Utf8String[len 1..=2];\ntype Clash = (s: Short where s.len >= 5);\nx: Clash = \"\";\n",
        CheckConfig::UNIFORM_BLOCKS,
    );
    let codes: Vec<&str> = clash_unit
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(codes.contains(&E_INVALID_RANGE) && codes.contains(&"E_TYPE_MISMATCH"));
    assert_err_code(
        "type Short = Utf8String[len 1..=2];\ntype Clash2 = Short[len 5..=10];\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "type NoNl = (s: Utf8String where !s.contains(\"\\n\"));\ntype BadNl = (s: NoNl where s.contains(\"\\n\"));\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "type Short = Utf8String[len 1..=2];\ntype Long = Utf8String[len 5..=10];\ntype ClashAnd = Short & Long;\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "type NoNl = (s: Utf8String where !s.contains(\"\\n\"));\ntype HasNl = (s: Utf8String where s.contains(\"\\n\"));\ntype ClashOp = NoNl & HasNl;\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "struct A { s: Utf8String[len 1..=2] }\nstruct B { s: Utf8String[len 5..=10] }\ntype BadAB = A & B;\n",
        E_INVALID_RANGE,
    );
    assert_ok(
        r#"
type GoodAnd = Utf8String[len 1..=10] & (s: Utf8String where !s.contains("\n"));
ok_and: GoodAnd = "hi";
"#,
    );
    assert_err_code(
        "type GoodAnd = Utf8String[len 1..=10] & (s: Utf8String where !s.contains(\"\\n\"));\nb: GoodAnd = \"\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type GoodAnd = Utf8String[len 1..=10] & (s: Utf8String where !s.contains(\"\\n\"));\nb: GoodAnd = \"a\\nb\";\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    Ok(())
}

#[test]
fn p0_5_unary_neg_const_pred_and_const_bracket_ranges() -> TestRes {
    assert_ok(
        r#"
type PosSq = (x: int where x * x == 4 && -x < 0);
type UnitAdd = (x: int where x * x == 1 && x + (-1) == 0);
type DoubleNeg = (x: int where -(-x) == 3 && x * x == 9);
p1: PosSq = 2;
u1: UnitAdd = 1;
d1: DoubleNeg = 3;
N = 5;
x_n: int[N] = 5;
y_0: int[0, N] = 0;
y_n: int[0, N] = 5;
PI = 3.0;
f_pi: f64[PI] = 3.0;
"#,
    );
    assert_ok_mode(
        "f() -> int { local N = 5; local x: int[N] = 5; local y: int[0, N] = 0; x + y }\n",
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert_ok_mode(
        "f() -> int { N = 5; x: int[N] = 5; y: int[0, N] = 5; x + y }\n",
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code(
        "type PosSq = (x: int where x * x == 4 && -x < 0);\nbad: PosSq = -2;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type UnitAdd = (x: int where x * x == 1 && x + (-1) == 0);\nbad: UnitAdd = -1;\n",
        E_WHERE_REFINEMENT_UNPROVED,
    );
    assert_err_code(
        "type LinNeg = (x: int where x + (-1) == 0);\nbad: LinNeg = 2;\n",
        "E_TYPE_MISMATCH",
    );
    assert_err_code("N = 5;\nx: int[N] = 4;\n", "E_TYPE_MISMATCH");
    assert_err_code("N = 5;\nx: int[0, N] = 3;\n", "E_TYPE_MISMATCH");
    assert_err_code("PI = 3.0;\nx: f64[PI] = 2.0;\n", "E_TYPE_MISMATCH");
    assert_err_code("N = 5;\nx: int[0..=3][N] = 1;\n", E_INVALID_RANGE);
    assert_err_code("PI = 3.0;\nx: f64[0.0..=1.0][PI] = 1.0;\n", E_INVALID_RANGE);
    assert_err_code("N = 5;\nx: f64[N] = 5.0;\n", E_INVALID_RANGE);
    assert_err_code("x: f64[bogus] = 1.0;\n", E_INVALID_RANGE);
    assert_ok("x: f64[> 0] = 1.0;\n");
    assert_err_code(
        "f(n: int) -> Utf8String[len n..=5] = \"a\";\n",
        E_INVALID_RANGE,
    );
    assert_err_code(
        "f(n: int) -> Utf8String[len 1..=n] = \"a\";\n",
        E_INVALID_RANGE,
    );
    Ok(())
}

#[test]
fn rich_struct_fields_and_with_updates_cover_card_rat_and_where() -> TestRes {
    assert_ok_mode(
        r#"
type Line = (s: Utf8String where !s.contains("\n"));
struct Rich { st: Set(int)[card 1..=2], r: rat[num 1..=4, den 1..=4], line: Line }
struct RichWide { st: Set(int)[card 1..=4], r: rat[num 0..=8, den 1..=8], line: Line }
widen(x: Rich) -> RichWide = x;
ok_rich() -> RichWide {
  a = Rich(st: { 1 }, r: 1.5r, line: "hi");
  b: Rich = a with { st = { 1, 2 }, r = 0.5r, line = "ok" };
  clean_v: Line = "clean";
  c: Rich = { st: { 1 }, r: 1r, line: clean_v };
  _ = widen(c);
  widen(b)
}
"#,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
type Line = (s: Utf8String where !s.contains("\n"));
struct Rich { st: Set(int)[card 1..=2], r: rat[num 1..=4, den 1..=4], line: Line }
bad_card() -> Rich { a = Rich(st: { 1 }, r: 1r, line: "ok"); a with { st = {} } }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
type Line = (s: Utf8String where !s.contains("\n"));
struct Rich { st: Set(int)[card 1..=2], r: rat[num 1..=4, den 1..=4], line: Line }
bad_rat() -> Rich { a = Rich(st: { 1 }, r: 1r, line: "ok"); a with { r = -1r } }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code_mode(
        r#"
type Line = (s: Utf8String where !s.contains("\n"));
struct Rich { st: Set(int)[card 1..=2], r: rat[num 1..=4, den 1..=4], line: Line }
bad_line() -> Rich { a = Rich(st: { 1 }, r: 1r, line: "ok"); a with { line = "a\nb" } }
"#,
        E_WHERE_REFINEMENT_UNPROVED,
        CheckConfig::DOT_ASSIGN,
    );
    assert_err_code(
        r#"
type Line = (s: Utf8String where !s.contains("\n"));
struct Rich { st: Set(int)[card 1..=2], r: rat[num 1..=4, den 1..=4], line: Line }
struct RichWide { st: Set(int)[card 1..=4], r: rat[num 0..=8, den 1..=8], line: Line }
narrow_bad(x: RichWide) -> Rich = x;
"#,
        E_WHERE_REFINEMENT_UNPROVED,
    );
    Ok(())
}
