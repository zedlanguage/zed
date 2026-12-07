//! Regression tests for `@hash` canonical export addressing:
//! 1. Multi-parameter named labels on `local` helpers and lambdas enter the hash.
//! 2. Single-parameter rename invariance on `local` helpers is preserved.
//! 3. Large mutually recursive local SCCs (`S > 16`) remain declaration-order
//!    invariant and body-change sensitive in `O(n log n)`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::compute_unit_export_address;
use zed_span::FileId;
use zed_syntax::parse_module;

fn hash_src(src: &str) -> Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse error: {:?}", parsed.errors);
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn local_and_lambda_multi_named_param_order_changes_export_hash() {
    let local_ab =
        hash_src("local g(a: int, b: int) -> int = a - b;\nh() -> int = g(a: 5, b: 3);\n");
    let local_ba =
        hash_src("local g(b: int, a: int) -> int = b - a;\nh() -> int = g(a: 5, b: 3);\n");
    assert_ne!(
        local_ab, local_ba,
        "swapping named parameter order on multi-param local helper must change @hash"
    );

    let lam_ab = hash_src("f = (a: int, b: int) -> a - b;\n");
    let lam_ba = hash_src("f = (b: int, a: int) -> b - a;\n");
    assert_ne!(
        lam_ab, lam_ba,
        "swapping named parameter order on multi-param lambda must change @hash"
    );

    // Guard: single-parameter local helper remains alpha-rename invariant.
    let single_n = hash_src("local g(n: int) -> int = n + 1;\nh() -> int = g(1);\n");
    let single_m = hash_src("local g(m: int) -> int = m + 1;\nh() -> int = g(1);\n");
    assert_eq!(
        single_n, single_m,
        "single-parameter local helper must remain rename-invariant"
    );
}

#[test]
fn large_local_scc_is_decl_order_invariant_and_body_sensitive() {
    let build_ring = |reverse: bool, tweak_zero: bool| -> String {
        let mut src = String::new();
        let indices: Vec<usize> = if reverse {
            (0..64).rev().collect()
        } else {
            (0..64).collect()
        };
        for i in indices {
            let next = (i + 1) % 64;
            if tweak_zero && i == 0 {
                let _ = writeln!(src, "local f{i}(x: int) -> int = f{next}(x) + 1;");
            } else {
                let _ = writeln!(src, "local f{i}(x: int) -> int = f{next}(x);");
            }
        }
        src.push_str("e() -> int = f0(1);\n");
        src
    };

    let h_fwd = hash_src(&build_ring(false, false));
    let h_rev = hash_src(&build_ring(true, false));
    let h_mod = hash_src(&build_ring(false, true));
    assert_eq!(
        h_fwd, h_rev,
        "large SCC hash must be declaration-order invariant"
    );
    assert_ne!(h_fwd, h_mod, "large SCC hash must detect body modification");
}

#[test]
fn export_hash_covers_par_bool_annotated_expr_and_lambda_defaults() {
    let base = hash_src(
        "f(a: bool, b: bool) -> bool = a &&& b ||| false;\n\
         g(x: int) -> int = @pure (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (positional x: int = 3) -> x + 1;\n",
    );
    let diff_par = hash_src(
        "f(a: bool, b: bool) -> bool = a ||| b &&& false;\n\
         g(x: int) -> int = @pure (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (positional x: int = 3) -> x + 1;\n",
    );
    let diff_annot = hash_src(
        "f(a: bool, b: bool) -> bool = a &&& b ||| false;\n\
         g(x: int) -> int = @fast (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (positional x: int = 3) -> x + 1;\n",
    );
    let same_pos_rename = hash_src(
        "f(a: bool, b: bool) -> bool = a &&& b ||| false;\n\
         g(x: int) -> int = @pure (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (positional y: int = 3) -> y + 1;\n",
    );
    assert_ne!(base, diff_par);
    assert_ne!(base, diff_annot);
    assert_eq!(base, same_pos_rename);
}
