//! Edge-case coverage tests for top-level declaration ordering (`infer_decl::order`),
//! constant range-bound seeding and lowering (`lit::range`), and witness helpers.

use std::error::Error;

use zed_check::check_module_source;
use zed_check::diag::E_INVALID_RANGE;
use zed_check::witness::collect_injective_annots;
use zed_intern::Interner;
use zed_span::FileId;

fn check_src(src: &str) -> (Interner, zed_check::TypedUnit) {
    let mut interner = Interner::new();
    let (_parsed, _resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    (interner, typed)
}

fn diag_codes(typed: &zed_check::TypedUnit) -> Vec<&'static str> {
    typed.diags.as_slice().iter().map(|d| d.code.0).collect()
}

#[test]
fn decl_order_ufcs_hubs_overload_cache_invalidation_and_expr_shapes() -> Result<(), Box<dyn Error>>
{
    // 1. Forward UFCS calls (including repeated calls hitting hub cache) + overload cache invalidation.
    let src = r#"
ov(x: int) -> int = x + 1;
ov(x: bool) -> bool = x;
use_ov = ov;

use_ufcs_a(x: int) -> int = x.inc();
use_ufcs_b(x: int) -> int = x.inc();
inc(x: int) = x + 1;

@ensure(target(1) > 0)
struct Holder {
    v: int = target(1),
}

@invariant(true)

call_expr_shapes(xs: [int], r: { a: int }, flag: bool) -> int = {
    local a = -target(1);
    local b = xs[target(0)] else _ -> 0;
    local c = 0..=target(1);
    local d = { a: target(1) };
    local e = r with { a = target(1) };
    local f = if flag { target(1) } else { target(0) };
    local g = match target(1) {
        n where n > target(0) -> n,
        _ -> 0,
    };
    local h = for i in 0..=1 where i == target(0) { i };
    local j = 1.inc();
    return a + b + f + g + j;
};

target(x: int) = x + 1 test { 1 -> 2 };
target(1);
"#;
    let (_, unproved) = check_src(src);
    let diags = unproved.diags.as_slice();
    assert_eq!(diags.len(), 1, "{diags:?}");
    assert_eq!(diags[0].code.as_str(), "E_OBLIGATION_UNPROVED");
    let (_, typed) = check_src(&src.replace("@ensure(target(1) > 0)", "@ensure(2 > 0)"));
    assert!(
        !typed.has_errors(),
        "decl ordering across UFCS/expr shapes must succeed cleanly, got {:?}",
        typed.diags.as_slice()
    );
    Ok(())
}

#[test]
fn range_const_seeding_cycles_memo_precision_and_error_edges() -> Result<(), Box<dyn Error>> {
    // 1. Chained int & float const bindings (all 4 IEEE float widths, unary neg, arithmetic, memo hit).
    let ok_src = r#"
@pure
BASE = 4;
DOUBLE = BASE + BASE;
SHIFT = -(DOUBLE - 2) * -1;
F64_HI = (1.0 + 1.0) / 2.0;
F64_LO = 2.0 - 0.5 * 4.0;
F32_HI = 1.0f32;
F16_HI = 1.0f16;
BF16_HI = 1.0bf16;
INT_BOUND = 2;

use_all(
    a: int[0..=SHIFT],
    b: f64[F64_LO..<F64_HI],
    c: f32[0.0..<F32_HI],
    d: f16[0.0..<F16_HI],
    e: bf16[0.0..<BF16_HI],
    f: f64[0.0..<INT_BOUND],
    g: f64[..<1.0],
    h: f64[0.0..],
    i: int[0..=1 + 2 * 3 - 1],
    j: f64[0.0..=1.0 + 1],
    k: f64[0.0..=1 + 1.0],
) -> int = a;
"#;
    let (_, t_ok) = check_src(ok_src);
    assert!(
        !t_ok.has_errors(),
        "valid constant range bounds must succeed, got {:?}",
        t_ok.diags.as_slice()
    );

    // 2. Cyclic constant, non-const reference, float-in-int-range, invalid float lower bound,
    //    and half-open below -Inf must all fail with E_INVALID_RANGE (never silently widen).
    for bad in [
        "CYC = CYC + 1;\nf(x: int[0..=CYC]) -> int = 0;\n",
        "helper(x: int) -> int = x;\nREF = helper;\nf(x: int[0..=REF]) -> int = 0;\n",
        "FLT = 1.5;\nf(x: int[0..=FLT]) -> int = 0;\n",
        "f(x: f64) -> f64[x..=1.0] = 0.5;\n",
        "f(x: f64[..<(-1.0 / 0.0)]) -> int = 0;\n",
        "f(x: int[0..=(1 / 2)]) -> int = 0;\n",
        "S = \"hi\";\nf(x: int[0..=S]) -> int = 0;\n",
        "f(x: int[0..=unknown_sym]) -> int = 0;\n",
    ] {
        let (_, t) = check_src(bad);
        assert!(
            diag_codes(&t).contains(&E_INVALID_RANGE),
            "expected E_INVALID_RANGE for `{bad}`, got {:?}",
            diag_codes(&t)
        );
    }
    Ok(())
}

#[test]
fn collect_injective_annots_covers_proved_bijective_and_assumed() -> Result<(), Box<dyn Error>> {
    let src = r#"
@injective
f_inj(x: int) -> int = x + 1;
@bijective
f_bij(x: int) -> int = x + 2;
@assume(#injective)
f_asm(x: int) -> int = x + 3;
@pure
f_plain(x: int) -> int = x;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        !typed.has_errors(),
        "unexpected: {:?}",
        typed.diags.as_slice()
    );
    let map = collect_injective_annots(&parsed.arena, &parsed.top_decls, &resolved, &interner);
    assert_eq!(map.len(), 3, "expected 3 annotated injective functions");
    Ok(())
}
