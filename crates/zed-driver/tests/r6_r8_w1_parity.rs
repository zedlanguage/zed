//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) for `R6-R8-W1`:
//! - `R6-R8-U1`: lexical `DefId` struct resolution & sequential block-struct
//!   scoping (`P1a`, `P2e`, `P10a`, `D2`, `D2w`, `D3`, `D3f`, `D3g`).
//! - `R6-R8-U6` (`W13`): 3-level diamond struct import (`L`/`R` -> `Mid` -> `Sub`).
//! - `R6-R8-U5`: call-site positional binding for indirect `Ty::Fn`
//!   values (`local w = named_fn; w(b: 1, a: 2)`) vs direct named calls.

#![forbid(unsafe_code)]

use std::error::Error;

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
fn r6_r8_u1_lexical_struct_scoping_d2_d2w_p1a_p10a_four_way_parity() -> TestRes {
    let src = r#"
struct Base { x: int = 1, y: int = x + 1 }
struct Mid { import Base, x: int = 2, z: int = x + 10 }
struct S { v: int = 222 }

other_fn() -> int = {
    struct S { v: int = 111 }
    S().v
};

case_d2() -> int = {
    local a = {
        struct S { v: int = 111 }
        S().v
    };
    struct Sub { import S, k: int = 0 }
    Sub().v * 1000 + a
};

case_d2w() -> int = {
    struct Sub { import S, k: int = 0 }
    Sub().v * 1000 + other_fn()
};

main() -> (int, int, int, int, int) = {
    local m = Mid();
    (m.x, m.y, m.z, case_d2(), case_d2w())
};
"#;
    assert_four_way_exact(
        "r6_r8_u1_d2_d2w_p10a",
        src,
        "tuple:(int:2,int:3,int:12,int:222111,int:222111)",
    )
}

#[test]
fn r6_r8_u1_sequential_block_structs_d3_d3f_d3g_p2e_four_way_parity() -> TestRes {
    let src = r#"
struct S { v: int = 222 }

case_d3() -> int = {
    struct SubBefore { import S, k: int = 0 }
    struct S { v: int = 111 }
    struct SubAfter { import S, k: int = 0 }
    SubBefore().v * 1000 + SubAfter().v
};

case_d3f() -> int = {
    hh() -> int = 0;
    struct SubBefore { import S, k: int = 0 }
    struct S { v: int = 111 }
    SubBefore().v + hh()
};

case_d3g() -> int = {
    local before = S().v;
    struct S { v: int = 111 }
    local after = S().v;
    before * 1000 + after
};

main() -> (int, int, int) = (case_d3(), case_d3f(), case_d3g());
"#;
    assert_four_way_exact(
        "r6_r8_u1_d3_d3f_d3g_p2e",
        src,
        "tuple:(int:222111,int:222,int:222111)",
    )
}

#[test]
fn r6_r8_u6_w13_three_level_diamond_first_import_wins_four_way_parity() -> TestRes {
    let src = r#"
struct L { v: int = 1 }
struct R { v: int = 2 }
struct MidLR { import L, import R }
struct SubLR { import MidLR }
struct MidRL { import R, import L }
struct SubRL { import MidRL }

main() -> (int, int, int, int) = (
    MidLR().v,
    SubLR().v,
    MidRL().v,
    SubRL().v,
);
"#;
    assert_four_way_exact(
        "r6_r8_u6_w13_three_level_diamond",
        src,
        "tuple:(int:1,int:1,int:2,int:2)",
    )
}

#[test]
fn r6_r8_u5_indirect_fn_value_positional_binding_four_way_parity() -> TestRes {
    let src = r#"
named_fn(a: int, b: int) -> int = a * 10 + b;
call_hof(f: (a: int, b: int) -> int) -> int = f(b: 3, a: 4);

main() -> (int, int, int) = {
    local w = named_fn;
    (
        w(b: 1, a: 2),
        call_hof(named_fn),
        named_fn(b: 1, a: 2),
    )
};
"#;
    assert_four_way_exact(
        "r6_r8_u5_indirect_fn_positional",
        src,
        "tuple:(int:21,int:43,int:21)",
    )
}
