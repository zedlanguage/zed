//! Tests for R1 surface type lowering, range refinements, type aliases,
//! literals, forward domain arithmetic, comparisons, collections, and invalid
//! operator/type diagnostics.

use zed_check::check_module_source;
use zed_check::diag::{E_INVALID_OPERATOR, E_INVALID_RANGE, E_UNKNOWN_TYPE};
use zed_check::ty_lower::lower_builtin_type_name;
use zed_intern::Interner;
use zed_span::FileId;
use zed_types::{TypeArena, format_type, is_subtype};

fn check(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

#[test]
fn builtin_type_names_cover_all_r1_primitives() {
    let mut arena = TypeArena::new();
    for name in [
        "int",
        "u8",
        "u16",
        "u32",
        "u64",
        "i8",
        "i16",
        "i32",
        "i64",
        "rat",
        "f16",
        "bf16",
        "f32",
        "f64",
        "bool",
        "Utf8String",
        "String",
        "Bytes",
        "Float",
        "Num",
        "any",
        "Any",
        "never",
        "Never",
        "Unit",
    ] {
        assert!(
            lower_builtin_type_name(&mut arena, name).is_some(),
            "expected builtin `{name}` to lower"
        );
    }
    assert!(lower_builtin_type_name(&mut arena, "NoSuchBuiltin").is_none());
}

#[test]
fn type_lowering_all_r1_constructs_and_aliases() {
    let src = r#"
type Byte = int[0..=255];
type Small = Byte;
type HalfOpen = int[0..<10];
type OpenHi = int[1..];
type OpenLo = int[..=100];
type OpenLoExcl = int[..<10];
type UnitFloat = f64[0.0..=1.0];
type HalfFloat = f64[0.0..<1.0];
type SmallF32 = f32[0.0..=1.0];
type SignedRange = int[-10..=10];
type Pair = (int, bool);
type IntSet = Set(int);
type IntArr = [int];
type FnTy = (int, bool) -> Utf8String;
type UnionTy = int | bool | #err | #err(int);
type InterTy = int & int[0..=10];
type DiffTy = int \ 0;
type NegTy = !bool;
type AnyAtom = #_;

f(
    a: Small,
    b: HalfOpen,
    c: OpenHi,
    d: OpenLo,
    e: OpenLoExcl,
    g: UnitFloat,
    h: HalfFloat,
    i: SmallF32,
    j: SignedRange,
    k: Pair,
    l: IntSet,
    m: IntArr,
    n: FnTy,
    o: UnionTy,
    p: InterTy,
    q: DiffTy,
    r: NegTy,
    s: AnyAtom,
) -> Byte = a;
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn type_lowering_errors_unknown_cyclic_and_inverted_ranges() {
    let src = r#"
type A = B;
type B = A;
f(x: A) -> int = 1;
g(x: UnknownType) -> int = 1;
h(x: int[10..=5]) -> int = 1;
k(x: int[5..<5]) -> int = 1;
m(x: f64[2.0..=1.0]) -> int = 1;
n(x: f64[1.0..<1.0]) -> int = 1;
p(x: bool[0..=1]) -> int = 1;
q(x: UnknownGeneric(int)) -> int = 1;
"#;
    let (_interner, typed) = check(src);
    let codes: Vec<&str> = typed
        .diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect();
    assert!(
        codes.contains(&E_UNKNOWN_TYPE),
        "expected E_UNKNOWN_TYPE, got {codes:?}"
    );
    assert!(
        codes.contains(&E_INVALID_RANGE),
        "expected E_INVALID_RANGE, got {codes:?}"
    );
    assert!(
        codes.iter().filter(|&&c| c == E_INVALID_RANGE).count() >= 4,
        "expected >= 4 invalid range diagnostics, got {codes:?}"
    );
}

#[test]
fn literals_hex_oct_bin_bigint_floats_and_atoms() {
    let src = r#"
a: int = 0xFF;
b: int = 0o77;
c: int = 0b1010_0101;
d: int = 999999999999999999999999999999999;
e: f64 = 1.5;
f: f32 = 1.5f32;
g: f16 = 1.5f16;
h: bf16 = 1.5bf16;
i: f64 = 2.25f64;
j: rat = 1.5r;
k: Utf8String = "hello";
l: bool = true;
m: #ok = #ok;
n: #err(int) = #err(42);
o: #pair((int, bool)) = #pair(1, true);
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn refined_integer_arithmetic_propagates_exact_intervals() {
    let src = r#"
add_r(a: int[1..=5], b: int[2..=3]) -> int[3..=8] = a + b;
sub_r(a: int[10..=20], b: int[1..=5]) -> int[5..=19] = a - b;
mul_r(a: int[1..=5], b: int[2..=3]) -> int[2..=15] = a * b;
div_r(a: int[10..=20], b: int[2..=5]) -> int[2..=10] = a / b;
idiv_r(a: int[10..=20], b: int[2..=5]) -> int[2..=10] = a div b;
mod_r(a: int[0..=10], b: int[3..=3]) -> int[0..=2] = a mod b;
pow_r(a: int[2..=3], b: int[2..=3]) -> int[4..=27] = a ^ b;
neg_r(a: int[1..=5]) -> int[-5..=-1] = -a;
not_t() -> false = !true;
not_f() -> true = !false;
not_b(b: bool) -> bool = !b;
cmp_provable(a: int[1..=5], b: int[10..=20]) -> bool = a < b;
cmp_impossible(a: int[1..=5], b: int[10..=20]) -> bool = a > b;
cmp_eq_lit() -> bool = 3 == 3;
cmp_ne_lit() -> bool = 3 != 3;
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn float_rat_string_range_array_index_and_logical_ops() {
    let src = r#"
f_ops(a: f64[1.0..=2.0], b: f64[3.0..=4.0]) -> f64 = (a + b) - (a * b) / b;
f_neg(a: f64[1.0..=2.0]) -> f64 = -a;
f_div_zero(a: f64, b: f64) -> f64 | #divByZero = a / b;
f32_ops(a: f32, b: f32) -> f32 = a + b;
mixed_num(a: int, b: f64) -> f64 = f64(a) + b;
rat_ops(a: rat, b: rat) -> rat = -a + b;
rat_div(a: rat, b: rat) -> rat | #divByZero = a / b;
concat_s(a: Utf8String, b: Utf8String) -> Utf8String = a ++ b;
logic(a: bool, b: bool) -> bool = (a && b) || !a;
rng1() -> Range(int) = 0..=10;
rng2() -> Range(int) = 0..<10;
rng3() -> Range(int) = 0..;
arr_idx(xs: [int], i: int) -> int | #outOfBounds = xs[i];
arr_lit() -> [int] = [1, 2, 3];
tup_lit() -> (int, bool) = (1, true);
"#;
    let (_interner, typed) = check(src);
    assert!(
        !typed.has_errors(),
        "unexpected errors: {:?}",
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| &d.headline)
            .collect::<Vec<_>>()
    );
}

#[test]
fn invalid_operators_emit_structured_diagnostics() {
    let src = r#"
bad1() -> int = true + 1;
bad2() -> int = -"hi";
bad3() -> bool = !"hi";
bad4() -> Utf8String = 1 ++ 2;
bad5() -> bool = 1 && true;
bad6() -> bool = "a" < "b";
bad7() -> f64 = 1.0 mod 2.0;
bad8() -> Range(int) = "a"..="b";
bad9() -> Range(int) = 0..="b";
bad10() -> bool = 1 || false;
bad11() -> int = true ^ 2;
"#;
    let (interner, typed) = check(src);
    let op_errs: Vec<_> = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| d.code == E_INVALID_OPERATOR)
        .collect();
    assert!(
        op_errs.len() >= 10,
        "expected >= 10 E_INVALID_OPERATOR diagnostics, got {} ({:?})",
        op_errs.len(),
        typed
            .diags
            .as_slice()
            .iter()
            .map(|d| (&d.code, &d.headline))
            .collect::<Vec<_>>()
    );
    // Verify canonical type formatting (zero Unicode sentinel leakage).
    for d in &op_errs {
        assert!(!d.headline.contains('\u{FFFF}'));
    }
    let formatted = format_type(&typed.arena, &interner, typed.arena.int_ty);
    assert_eq!(formatted, "int");
    assert!(is_subtype(&typed.arena, typed.arena.never, typed.arena.int_ty).unwrap());
}
