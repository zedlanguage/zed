//! Soundness regression tests for `R2-02` covering:
//! 1. Record, struct, tuple, and range runtime-distinguishability checking,
//!    dependency-ordered short-circuiting guards, and ZIR/`KernelOracle` parity.
//! 2. Float literal pattern `0.0` / `-0.0` zero-equivalence and `NaN` emptiness.

use zed_check::diag::{
    E_RETURN_TYPE_MISMATCH, E_TYPE_REFUSAL, E_UNDISCRIMINATED_PAT, E_UNREACHABLE_MATCH_ARM,
};
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_check::lit::parse_float_pat_type;
use zed_check::{check_module_source, elaborate_checked, elaborate_module_source};
use zed_domains::{FloatInterval16, FloatInterval32, FloatInterval64, FloatIntervalBf16};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int};
use zed_span::FileId;
use zed_types::{FloatDomain, TypeArena};

fn check_codes(src: &str) -> Vec<String> {
    let mut interner = Interner::new();
    let (p, r, t) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        p.errors.is_empty(),
        "parse errors for:\n{src}\n{:?}",
        p.errors
    );
    assert!(
        r.errors.is_empty(),
        "resolve errors for:\n{src}\n{:?}",
        r.errors
    );
    t.diags
        .as_slice()
        .iter()
        .map(|d| d.code.as_str().to_owned())
        .collect()
}

#[test]
fn undiscriminated_record_struct_tuple_and_range_patterns_are_refused() {
    let cases = [
        // 1. Undiscriminated `struct Circle | Rect` (different field sets).
        r#"
struct Circle { r: int }
struct Rect { w: int, h: int }
area(s: Circle | Rect) -> int = match s {
    Circle(r:) -> r * r,
    Rect(w:, h:) -> w * h,
};
"#,
        // 2. Open record `{ x: }` on `{ x: int } | { y: int }`.
        r#"
pick(r: { x: int } | { y: int }) -> int = match r {
    { x: } -> x,
    { y: } -> y,
};
"#,
        // 3. Same field name with differing field types (`int` vs `Utf8String`).
        r#"
struct A { r: int }
struct B { r: Utf8String }
read(s: A | B) -> int = match s {
    A(r:) -> r + 1,
    B(r:) -> 0,
};
"#,
        // 4. Open record width downcast `{ a: int }` matched against `{ a:, b: }`.
        r#"
downcast(r: { a: int }) -> int = match r {
    { a:, b: } -> a,
    { a: } -> a,
};
"#,
        // 5. Record mixed with non-atom carrier `Point | int`.
        r#"
struct Point { x: int, y: int }
mix_rec(v: Point | int) -> int = match v {
    Point(x:, y:) -> x + y,
    _ -> 0,
};
"#,
        // 6. Tuple mixed with non-atom carrier `(int, int) | int`.
        r#"
mix_tup(v: (int, int) | int) -> int = match v {
    (a, b) -> a + b,
    _ -> 0,
};
"#,
        // 7. Mixed tuple arities `(int,) | (int, int)`.
        r#"
mix_arity(v: (int,) | (int, int)) -> int = match v {
    (a, b) -> a + b,
    (a,) -> a,
};
"#,
        // 8. Integer range mixed with non-atom carrier `int | bool`.
        r#"
mix_range(v: int | bool) -> int = match v {
    (0..=9) -> 1,
    _ -> 0,
};
"#,
        // 9. Refined struct union `Pos | Neg` without a discriminating field test.
        r#"
struct Pos { x: int[1..] }
struct Neg { x: int[-100..=-1] }
sign_bad(s: Pos | Neg) -> int = match s {
    Pos(x:) -> x,
    Neg(x:) -> 0 - x,
};
"#,
    ];

    for src in cases {
        let mut interner = Interner::new();
        let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
        assert!(parsed.errors.is_empty(), "parse errors:\n{src}");
        assert!(resolved.errors.is_empty(), "resolve errors:\n{src}");
        let codes: Vec<&str> = typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&E_UNDISCRIMINATED_PAT),
            "expected E_UNDISCRIMINATED_PAT for:\n{src}\ngot: {codes:?}"
        );
        // Full elaboration refuses because checking failed.
        assert!(elaborate_checked(&parsed.arena, &resolved, &typed, &interner).is_err());
        // Defense-in-depth: direct ZIR and Kernel lowering also refuse!
        assert!(
            lower_unit_to_zir(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .is_err(),
            "direct ZIR lowering must refuse:\n{src}"
        );
        assert!(
            lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .is_err(),
            "direct Kernel lowering must refuse:\n{src}"
        );
    }
}

#[test]
fn discriminated_and_atom_guarded_records_tuples_and_ranges_run_in_zir_and_kernel() {
    let src = r#"
struct Circle { tag: #circle, r: int }
struct Rect { tag: #rect, w: int, h: int }
struct Point { x: int, y: int }
struct Pos { x: int[1..] }
struct Neg { x: int[-100..=-1] }

// Reversed field order (`r: 0` written BEFORE `tag: #circle`) must guard `tag` FIRST so `Rect` never crashes!
area(s: Circle | Rect) -> int = match s {
    Circle(r: 0, tag: #circle) -> 100,
    Circle(tag: #circle, r:) -> r * r,
    Rect(w:, h:, tag: #rect) -> w * h,
};

// Arm 1 omits `tag: #y` because Arm 0's `tag: #x` already eliminated `#x`.
pick_disc(r: { tag: #x, x: int } | { tag: #y, y: int }) -> int = match r {
    { tag: #x, x: } -> x,
    { y: } -> y,
};

// Shared field `{ x: }` is guaranteed on EVERY variant.
common_x(r: { tag: #a, x: int } | { tag: #b, x: int }) -> int = match r {
    { x: } -> x,
};

// `Record | Atom` with record arm FIRST requires `!IsAnyAtom` guard before `RecordGet`/`Term::Field`.
point_or_none(p: Point | #none) -> int = match p {
    Point(x:, y:) -> x + y,
    #none -> 0,
};

// `Tuple | Atom` with tuple arm FIRST requires `!IsAnyAtom` guard, and `(#num, 0)` short-circuits!
tup_or_none(t: (int, int) | #none) -> int = match t {
    (a, b) -> a + b,
    #none -> 0,
};

tup_disc(p: (#num, int) | (#flag, bool)) -> int = match p {
    (#num, 0) -> 50,
    (#num, n) -> n,
    (#flag, true) -> 1,
    (#flag, false) -> 2,
};

// `Int | Atom` with Range & Lit arms BEFORE `#none` requires `!IsAnyAtom` guard!
range_or_none(x: int | #none) -> int = match x {
    (0..=9) -> x + 1,
    10 -> 100,
    #none -> 7,
    n -> n,
};

// Named-field atom whose payload is `Record | Atom` (`#box({ x: int } | #empty)`).
box_or_empty(v: #box({ x: int } | #empty)) -> int = match v {
    #box(x:) -> x,
    #box(#empty) -> 9,
};

// Refined struct union discriminated by a real field range test `(1..)`!
sign_ok(s: Pos | Neg) -> int = match s {
    Pos(x: (1..)) -> 1,
    Neg(x:) -> 0 - x,
};

main() -> int = {
    local a = area(Circle(tag: #circle, r: 0))
        + area(Circle(tag: #circle, r: 4))
        + area(Rect(tag: #rect, w: 3, h: 5));
    local b = pick_disc({ tag: #x, x: 2 }) + pick_disc({ tag: #y, y: 8 });
    local c = common_x({ tag: #a, x: 3 }) + common_x({ tag: #b, x: 4 });
    local d = point_or_none(Point(x: 3, y: 4)) + point_or_none(#none);
    local e = tup_or_none((5, 6)) + tup_or_none(#none);
    local f = tup_disc((#num, 0)) + tup_disc((#num, 3)) + tup_disc((#flag, true)) + tup_disc((#flag, false));
    local g = range_or_none(5) + range_or_none(10) + range_or_none(#none) + range_or_none(20);
    local h = box_or_empty(#box({ x: 11 })) + box_or_empty(#box(#empty));
    local k = sign_ok(Pos(x: 5)) + sign_ok(Neg(x: -4));
    a + b + c + d + e + f + g + h + k
};
"#;
    let mut interner = Interner::new();
    let (p, r, t, elab) =
        elaborate_module_source(FileId(0), src, &mut interner).expect("sound R2 match elaboration");
    assert!(p.errors.is_empty());
    assert!(r.errors.is_empty());
    assert!(!t.has_errors(), "diags: {:?}", t.diags.as_slice());

    // ZIR text round-trip verifies all GammaBranch guards are structurally valid.
    let txt = zed_zir::format_module(&elab.module, &interner).expect("ZIR format");
    let parsed_zir = zed_zir::parse_module(&txt, &mut interner).expect("ZIR text round-trip");
    zed_zir::validate_module(&parsed_zir).expect("parsed ZIR validates");

    // KernelOracle execution proves every variant runs without MissingField or atom-bubble crashes!
    let val = elab
        .kernel
        .eval_entry(&mut interner)
        .expect("KernelOracle execution");
    // a = 100 + 16 + 15 = 131
    // b = 2 + 8 = 10
    // c = 3 + 4 = 7
    // d = 7 + 0 = 7
    // e = 11 + 0 = 11
    // f = 50 + 3 + 1 + 2 = 56
    // g = 6 + 100 + 7 + 20 = 133
    // h = 11 + 9 = 20
    // k = 1 + 4 = 5
    assert_eq!(
        val,
        Some(Value::Int(Int::from(
            131 + 10 + 7 + 7 + 11 + 56 + 133 + 20 + 5
        )))
    );
}

#[test]
fn float_zero_pattern_covers_both_zeros_and_nan_covers_nothing() {
    // 1. `0.0` followed by `-0.0` MUST flag `-0.0` as unreachable (covered by `0.0`).
    let dup_zero = r#"
f(x: f64) -> int = match x {
    0.0 -> 1,
    -0.0 -> 2,
    _ -> 3,
};
"#;
    assert_eq!(check_codes(dup_zero), vec![E_UNREACHABLE_MATCH_ARM]);

    // 2. Inside `0.0 -> x`, `x` narrows to `f64[-0.0..=+0.0]` (includes `-0.0`!),
    //    so returning `x` as `f64[0.0..=0.0]` (`+0.0` only) MUST be rejected!
    let narrow_zero = r#"
only_pos_zero(x: f64) -> f64[0.0..=0.0] = match x {
    0.0 -> x,
    _ -> 0.0,
};
"#;
    assert!(
        check_codes(narrow_zero)
            .iter()
            .any(|c| c == E_RETURN_TYPE_MISMATCH),
        "0.0 arm must narrow x to [-0.0, +0.0], not singleton +0.0"
    );

    // 3. `0.0` exhausts `f64[-0.0..=-0.0]` and `-0.0` exhausts `f64[0.0..=0.0]`.
    let exh_zeros = r#"
from_neg_zero(x: f64[-0.0..=-0.0]) -> int = match x {
    0.0 -> 1,
};
from_pos_zero(x: f64[0.0..=0.0]) -> int = match x {
    -0.0 -> 1,
};
"#;
    assert!(check_codes(exh_zeros).is_empty());

    // 4. Runtime execution: `match x { 0.0 -> 1.0 / x, _ -> 0.0 }` with `-0.0` takes arm 0 -> `-inf`.
    let run_zero = r#"
inv_zero(x: f64) -> f64 = match x {
    0.0 -> 1.0 / x,
    _ -> 0.0,
};
main() -> f64 = inv_zero(-0.0);
"#;
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        elaborate_module_source(FileId(0), run_zero, &mut interner).expect("elab zero match");
    let res = elab
        .kernel
        .eval_entry(&mut interner)
        .expect("kernel eval -0.0");
    assert_eq!(res, Some(Value::F64(CanonF64::new(f64::NEG_INFINITY))));

    // 5. Direct unit verification of `parse_float_pat_type` across all 4 precisions + NaN.
    let mut arena = TypeArena::new();
    let z64 = arena.float(FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(-0.0),
        CanonF64::new(0.0),
        false,
    )));
    assert_eq!(parse_float_pat_type(&mut arena, "0.0", false), Some(z64));
    assert_eq!(parse_float_pat_type(&mut arena, "0.0", true), Some(z64));
    assert_eq!(
        parse_float_pat_type(&mut arena, "NaN", false),
        Some(arena.never)
    );
    let one64 = arena.float(FloatDomain::F64(FloatInterval64::singleton(CanonF64::new(
        1.5,
    ))));
    assert_eq!(parse_float_pat_type(&mut arena, "1.5", false), Some(one64));

    let z32 = arena.float(FloatDomain::F32(FloatInterval32::closed(
        CanonF32::new(-0.0_f32),
        CanonF32::new(0.0_f32),
        false,
    )));
    assert_eq!(parse_float_pat_type(&mut arena, "0.0f32", false), Some(z32));
    let one32 = arena.float(FloatDomain::F32(FloatInterval32::singleton(CanonF32::new(
        1.5_f32,
    ))));
    assert_eq!(
        parse_float_pat_type(&mut arena, "1.5f32", false),
        Some(one32)
    );

    let z16 = arena.float(FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f64(-0.0),
        CanonF16::from_f64(0.0),
        false,
    )));
    assert_eq!(parse_float_pat_type(&mut arena, "0.0f16", false), Some(z16));
    let one16 = arena.float(FloatDomain::F16(FloatInterval16::singleton(
        CanonF16::from_f64(1.5),
    )));
    assert_eq!(
        parse_float_pat_type(&mut arena, "1.5f16", false),
        Some(one16)
    );

    let zbf = arena.float(FloatDomain::Bf16(FloatIntervalBf16::closed(
        CanonBf16::from_f64(-0.0),
        CanonBf16::from_f64(0.0),
        false,
    )));
    assert_eq!(
        parse_float_pat_type(&mut arena, "0.0bf16", false),
        Some(zbf)
    );
    let onebf = arena.float(FloatDomain::Bf16(FloatIntervalBf16::singleton(
        CanonBf16::from_f64(1.5),
    )));
    assert_eq!(
        parse_float_pat_type(&mut arena, "1.5bf16", false),
        Some(onebf)
    );
}

#[test]
fn fast_discriminated_four_variant_record_soundness_and_edges() {
    // >= 4 discriminated variants activates `MatchTracker` `FastDiscrimRecords` mode:
    // exercises disc hit, duplicate/unreachable disc tag, non-record Or arm, final single-variant
    // fallback omitting `tag`, wildcard arm, multi-variant missing-tag refusal, and unreachable record arm.
    let src_ok = r#"
type Quad = { tag: #a, x: int } | { tag: #b, y: int } | { tag: #c, z: int } | { tag: #d, w: int };

f1(q: Quad) -> int = match q {
    { tag: #a, x: } -> x,
    ({ tag: #b, y: v } | { tag: #c, z: v }) -> v,
    { w: } -> w,
};

f2(q: Quad) -> int = match q {
    { tag: #a, x: } -> x,
    _ -> 0,
};

main() -> int = f1({ tag: #a, x: 1 }) + f1({ tag: #b, y: 2 }) + f1({ tag: #c, z: 3 }) + f1({ tag: #d, w: 4 }) + f2({ tag: #d, w: 9 });
"#;
    let mut interner = Interner::new();
    let (_, _, _, elab) =
        elaborate_module_source(FileId(0), src_ok, &mut interner).expect("fast quad elab");
    assert_eq!(
        elab.kernel.eval_entry(&mut interner).expect("quad eval"),
        Some(Value::Int(Int::from(10)))
    );

    // Duplicate tag arm (`variants.get(&tag) == None`) is unreachable.
    let src_dup = r#"
type Quad = { tag: #a, x: int } | { tag: #b, y: int } | { tag: #c, z: int } | { tag: #d, w: int };
f(q: Quad) -> int = match q {
    { tag: #a, x: } -> x,
    { tag: #a, x: } -> 0,
    _ -> 1,
};
"#;
    assert_eq!(check_codes(src_dup), vec![E_UNREACHABLE_MATCH_ARM]);

    // Multi-variant fast-mode arm omitting `tag` (`variants.len() > 1`) is refused.
    let src_bad = r#"
type Quad = { tag: #a, x: int } | { tag: #b, y: int } | { tag: #c, z: int } | { tag: #d, w: int };
f(q: Quad) -> int = match q {
    { x: } -> x,
    _ -> 0,
};
"#;
    assert!(
        check_codes(src_bad)
            .iter()
            .any(|c| c == E_UNDISCRIMINATED_PAT)
    );

    // Unreachable record arm on non-record scrutinee (`rec_ty == never`).
    let src_unreach = r#"
f(n: int) -> int = match n {
    { x: } -> 1,
    _ -> 0,
};
"#;
    assert_eq!(check_codes(src_unreach), vec![E_UNREACHABLE_MATCH_ARM]);
}

#[test]
fn witness_branch_budget_refusal_propagates_to_match_diagnostics() {
    // 10-bool tuple with 19 width-2 oblique arms (zero unit boxes):
    // - every arm is reachable (no refusals during `check_arm`),
    // - `is_exhaustive` factors `(_, ..., false, false)` + `(_, ..., true, false)`
    //   into `(_, ..., false)`, then unit-peels `coord[9] -> true` and `coord[0..9] -> false`
    //   and proves `Ok(false)` (only `(false, ..., false, true)` remains),
    // - witness synthesis runs `reduce_unit_boxes` (no-op: all boxes have width 2)
    //   and searches `true` before `false` across coords `0..9`
    //   (511 failed branches > `MAX_COORD_BRANCHES = 256`), returning
    //   `Err(CoupledTupleCover)` which `match_check` must propagate as
    //   `E_TYPE_REFUSAL` instead of swallowing into `E_NON_EXHAUSTIVE`.
    let mut arms = Vec::new();
    for i in 0..9usize {
        for lit in ["false", "true"] {
            let mut pat = ["_"; 10];
            pat[i] = lit;
            pat[9] = lit;
            arms.push(format!("    ({}) -> 0,", pat.join(", ")));
        }
    }
    arms.push("    (_, _, _, _, _, _, _, _, true, false) -> 0,".to_owned());
    let src = format!(
        "f(x: (bool, bool, bool, bool, bool, bool, bool, bool, bool, bool)) -> int = match x {{\n{}\n}};\n",
        arms.join("\n")
    );
    let codes = check_codes(&src);
    assert_eq!(
        codes,
        vec![E_TYPE_REFUSAL],
        "expected exact E_TYPE_REFUSAL from witness synthesis refusal, got {codes:?}"
    );
}
