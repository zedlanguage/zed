//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R6-R9-W1` (`R6-R9-U1`..`R6-R9-U6`):
//! - `R6-R9-U1`: `Expr::Without` runtime evaluation parity.
//! - `R6-R9-U2`: legal structural record width subtyping, block-local `type`
//!   aliases, and sibling-field default shadowing.
//! - `R6-R9-U3`: punned and labeled call argument evaluation parity (matching
//!   the distinct `semantic_ast_digest_erasing_call_location` digests) and
//!   struct defaults calling earlier sibling callables.
//! - `R6-R9-U4`: deep closure wrapping (`wrap^6`), 2nd-order punned HOF
//!   (`apply2`), curried & thunked callables (`force`, `curry`), and 65-param
//!   higher-order callables.
//! - `R6-R9-U5`: deep memoized struct-import chains (`S0..S16`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_four_way_exact(tag: &str, src: &str, expected: &str) -> TestRes {
    let diff = verify_differential(tag, src, &OracleConfig::default())?;
    assert!(
        diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF {} >= {MAX_STANDALONE_AOT_BYTES}",
        diff.aot_size_bytes
    );
    assert_eq!(diff.kernel_canonical, expected, "[{tag}] kernel mismatch");
    assert_eq!(
        diff.kernel_canonical, diff.jit_pre_pe_canonical,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        diff.kernel_canonical, diff.jit_post_pe_canonical,
        "[{tag}] post-PE JIT mismatch"
    );
    assert_eq!(
        diff.kernel_canonical, diff.aot_canonical,
        "[{tag}] AOT ELF mismatch"
    );
    Ok(())
}

#[test]
fn r6_r9_u1_u2_without_width_subtyping_and_local_aliases_four_way_parity() -> TestRes {
    let src = r#"
struct PubRec { a: int, b: int }
read_a(r: { a: int }) -> int = r.a;

other_scope() -> int = {
    type T = () -> int;
    0
};

clean_scope() -> int = {
    type T = int;
    k(x: T) -> int = (x without names) + 1;
    k(41)
};

sibling_shadow(x: () -> int) -> int = {
    struct S { x: int = 1, y: int = x + 41 }
    local _unused = x;
    S().y
};

main() -> (int, int, int, int) = {
    local p = PubRec(a: 10, b: 20);
    local r: { a: int } = p;
    (
        read_a(p) + r.a,
        clean_scope(),
        sibling_shadow(() -> 99),
        other_scope(),
    )
};
"#;
    assert_four_way_exact(
        "r6_r9_u1_u2_without_width_alias",
        src,
        "tuple:(int:20,int:42,int:42,int:0)",
    )
}

#[test]
fn r6_r9_u3_punned_labeled_calls_and_sibling_callable_default_four_way_parity() -> TestRes {
    let src = r#"
sub_ab(a: int = 0, b: int = 0) -> int = a - b;
run_pun_a(a: int, b: int) -> int = a + b + sub_ab(a:);
run_pun_b(a: int, b: int) -> int = a + b + sub_ab(b:);
pure_seven() -> int = 7;
struct Sd { a: () -> int, b: int = a() }

main() -> (int, int, int, int, int) = (
    run_pun_a(10, 3),
    run_pun_b(10, 3),
    sub_ab(a: 10, b: 3),
    sub_ab(b: 10, a: 3),
    Sd(a: pure_seven).b,
);
"#;
    assert_four_way_exact(
        "r6_r9_u3_pun_label_sd",
        src,
        "tuple:(int:23,int:10,int:7,int:-7,int:7)",
    )
}

#[test]
fn r6_r9_u4_deep_wrap_punned_hof_curry_thunk_and_big65_four_way_parity() -> TestRes {
    let mut big65_params = String::from("a0: int");
    let mut big65_args = String::from("99");
    for i in 1..64 {
        let _ = write!(big65_params, ", a{i}: int");
        big65_args.push_str(", 0");
    }
    big65_params.push_str(", cb: (int) -> int");
    big65_args.push_str(", inc");
    let src = format!(
        r#"
inc(x: int) -> int = x + 1;
wrap(g: (int) -> int) -> ((int) -> int) = (x: int) -> g(x);
apply(f: (int) -> int, x: int) -> int = f(x);
apply2(g: ((int) -> int, int) -> int, h: (int) -> int, x: int) -> int = g(h, x);
force(t: () -> ((int) -> int), x: int) -> int = {{ local d = t(); d(x) }};
curry(g: (int) -> int) -> ((int) -> ((int) -> int)) = (a: int) -> (b: int) -> g(a + b);
big65({big65_params}) -> int = cb(a0);

main() -> (int, int, int, int, int) = {{
    local w6 = wrap(wrap(wrap(wrap(wrap(wrap(inc))))));
    local h = wrap(inc);
    local c = curry(inc);
    local d = c(10);
    (
        w6(41),
        apply2(g: apply, h:, x: 5),
        force(() -> inc, 8),
        d(31),
        big65({big65_args}),
    )
}};
"#
    );
    assert_four_way_exact(
        "r6_r9_u4_deep_wrap_curry_big65",
        &src,
        "tuple:(int:42,int:6,int:9,int:42,int:100)",
    )
}

#[test]
fn r6_r9_u5_memoized_import_chain_four_way_parity() -> TestRes {
    let mut src = String::from("struct S0 { f: int = 42 }\n");
    for i in 1..=16 {
        let _ = writeln!(src, "struct S{i} {{ import S{} }}", i - 1);
    }
    src.push_str("main() -> (int, int, int) = (S0().f, S8().f, S16().f);\n");
    assert_four_way_exact(
        "r6_r9_u5_memoized_import_chain",
        &src,
        "tuple:(int:42,int:42,int:42)",
    )
}
