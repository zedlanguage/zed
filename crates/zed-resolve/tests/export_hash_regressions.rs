//! Regression tests for `@hash` canonical export addressing:
//! 1. Multi-parameter named labels on `local` helpers and lambdas enter the hash.
//! 2. Single-parameter rename invariance on `local` helpers is preserved.
//! 3. Large mutually recursive local SCCs (`S > 16`) remain declaration-order
//!    invariant and body-change sensitive in `O(n log n)`.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::Digest;
use zed_intern::StringInterner;
use zed_resolve::{Capability, compute_unit_export_address, scan_unit_direct_capabilities};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module, parse_module_with_mode};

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
         k = (x: int = 3) -> x + 1;\n",
    );
    let diff_par = hash_src(
        "f(a: bool, b: bool) -> bool = a ||| b &&& false;\n\
         g(x: int) -> int = @pure (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (x: int = 3) -> x + 1;\n",
    );
    let diff_annot = hash_src(
        "f(a: bool, b: bool) -> bool = a &&& b ||| false;\n\
         g(x: int) -> int = @fast (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (x: int = 3) -> x + 1;\n",
    );
    let diff_lam_param_rename = hash_src(
        "f(a: bool, b: bool) -> bool = a &&& b ||| false;\n\
         g(x: int) -> int = @pure (x + 1);\n\
         h = (a: int = 1, b: int = 2) -> a - b;\n\
         k = (y: int = 3) -> y + 1;\n",
    );
    assert_ne!(base, diff_par);
    assert_ne!(base, diff_annot);
    assert_ne!(base, diff_lam_param_rename);
}

fn hash_src_mode(src: &str, mode: SyntaxMode) -> Digest {
    let mut interner = StringInterner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, mode);
    assert!(parsed.errors.is_empty(), "parse error: {:?}", parsed.errors);
    compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner)
}

#[test]
fn effect_only_foreign_annotations_skip_ungrantable_capability_demands() {
    let eff_src = "\
        @foreign(pure: true)\n\
        fp: (int) -> int;\n\
        @foreign(readOnly: true)\n\
        fro: (int) -> int;\n\
        @foreign(readsExternal: true, orderIndependent: true)\n\
        froi: () -> int;\n\
        @foreign(writesExternal: true, commutes: #all)\n\
        fwc: (int) -> int;\n";
    let mut interner = StringInterner::new();
    let parsed = parse_module(FileId(0), eff_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let caps = scan_unit_direct_capabilities(&parsed.arena, &parsed.top_decls, &interner);
    assert!(
        caps.is_empty(),
        "effect-only @foreign annotations must not demand foreign capabilities: {caps:?}"
    );

    let neg_src = "\
        @foreign(\"libc\", \"puts\")\n\
        f_lib: (int) -> int;\n\
        @foreign(unknownFlag: true)\n\
        f_unknown: (int) -> int;\n\
        @foreign()\n\
        f_empty: () -> int;\n";
    let mut it2 = StringInterner::new();
    let p2 = parse_module(FileId(0), neg_src, &mut it2);
    assert!(p2.errors.is_empty(), "{:?}", p2.errors);
    let neg_caps: Vec<Capability> = scan_unit_direct_capabilities(&p2.arena, &p2.top_decls, &it2)
        .into_iter()
        .map(|(_, u)| u.capability)
        .collect();
    assert_eq!(
        neg_caps,
        vec![
            Capability::Foreign("libc".to_owned()),
            Capability::Foreign("<undecodable>".to_owned()),
            Capability::Foreign("<undecodable>".to_owned()),
        ]
    );
}

#[test]
fn export_hash_includes_struct_laws_proof_trailers_and_erased_params() {
    // Struct laws (`RES-B-3`)
    let s_plain = hash_src("struct Pos { x: int }\n");
    let s_law_gt = hash_src("struct Pos { x: int, law pos() = x > 0 }\n");
    let s_law_ge = hash_src("struct Pos { x: int, law pos() = x >= 0 }\n");
    let s_law_nm = hash_src("struct Pos { x: int, law nonneg() = x > 0 }\n");
    let s_law_p1 = hash_src("struct Pos { x: int, law shift(a: int) = x + a > a }\n");
    let s_law_p2 = hash_src("struct Pos { x: int, law shift(b: int) = x + b > b }\n");
    assert_ne!(s_plain, s_law_gt);
    assert_ne!(s_law_gt, s_law_ge);
    assert_ne!(s_law_gt, s_law_nm);
    assert_eq!(s_law_p1, s_law_p2);

    // Callable `proof { ... }` trailers on functions and methods (`RES-B-4`)
    let f_no_proof = hash_src("f(x: int) -> int = x;\n");
    let f_proof_a = hash_src("f(x: int) -> int = x proof { x == x }\n");
    let f_proof_b = hash_src("f(x: int) -> int = x proof { x + 0 == x }\n");
    assert_ne!(f_no_proof, f_proof_a);
    assert_ne!(f_proof_a, f_proof_b);

    let m_no_proof = hash_src("struct Pt { x: int }\nPt.id(k: int) -> int = k;\n");
    let m_proof_a = hash_src("struct Pt { x: int }\nPt.id(k: int) -> int = k proof { k == k }\n");
    let m_proof_b =
        hash_src("struct Pt { x: int }\nPt.id(k: int) -> int = k proof { k + 0 == k }\n");
    assert_ne!(m_no_proof, m_proof_a);
    assert_ne!(m_proof_a, m_proof_b);

    // `@erased` parameter markers (`RES-B-5`)
    let fn_erased = hash_src("f(@erased g: int, x: int) -> int = x;\n");
    let fn_normal = hash_src("f(g: int, x: int) -> int = x;\n");
    assert_ne!(fn_erased, fn_normal);

    let lam_erased = hash_src("h = (@erased g: int, x: int) -> x;\n");
    let lam_normal = hash_src("h = (g: int, x: int) -> x;\n");
    assert_ne!(lam_erased, lam_normal);

    let law_erased = hash_src("law lw(@erased g: int, x: int) = x == x;\n");
    let law_normal = hash_src("law lw(g: int, x: int) = x == x;\n");
    assert_ne!(law_erased, law_normal);
}

#[test]
fn export_hash_includes_annotated_block_dot_bindings_and_local_flags() {
    // DotAssign annotated block-level bindings (`RES-B-6`)
    let dot_x = hash_src_mode("f() = { @inline .x = 1; };\n", SyntaxMode::DotAssign);
    let dot_y = hash_src_mode("f() = { @inline .y = 1; };\n", SyntaxMode::DotAssign);
    let loc_x = hash_src_mode("f() = { @inline x: int = 1; x };\n", SyntaxMode::DotAssign);
    let loc_y = hash_src_mode("f() = { @inline y: int = 1; y };\n", SyntaxMode::DotAssign);
    let wild = hash_src_mode("f() = { @inline _ = 1; 2 };\n", SyntaxMode::DotAssign);
    assert_ne!(dot_x, dot_y);
    assert_ne!(dot_x, loc_x);
    assert_ne!(loc_x, wild);
    assert_eq!(loc_x, loc_y);

    let mix_ab = hash_src_mode(
        "f(p: (int, int)) = { @inline .a, b = p; .c = b; };\n",
        SyntaxMode::DotAssign,
    );
    let mix_ad = hash_src_mode(
        "f(p: (int, int)) = { @inline .a, d = p; .c = d; };\n",
        SyntaxMode::DotAssign,
    );
    let mix_both = hash_src_mode(
        "f(p: (int, int)) = { @inline .a, .b = p; .c = b; };\n",
        SyntaxMode::DotAssign,
    );
    assert_eq!(mix_ab, mix_ad);
    assert_ne!(mix_ab, mix_both);

    let idx_a = hash_src_mode(
        "f() = { @inline .dp[i in 0..<2] = i; };\n",
        SyntaxMode::DotAssign,
    );
    let idx_b = hash_src_mode(
        "f() = { @inline .dp2[i in 0..<2] = i; };\n",
        SyntaxMode::DotAssign,
    );
    assert_ne!(idx_a, idx_b);

    // Legacy mode annotated block-level bindings (`local` vs exposed record field)
    let leg_exp_x = hash_src_mode("f() = { @inline x = 1; };\n", SyntaxMode::Legacy);
    let leg_exp_y = hash_src_mode("f() = { @inline y = 1; };\n", SyntaxMode::Legacy);
    let leg_loc_x = hash_src_mode("f() = { @inline local x = 1; x };\n", SyntaxMode::Legacy);
    let leg_loc_y = hash_src_mode("f() = { @inline local y = 1; y };\n", SyntaxMode::Legacy);
    assert_ne!(leg_exp_x, leg_exp_y);
    assert_ne!(leg_exp_x, leg_loc_x);
    assert_eq!(leg_loc_x, leg_loc_y);
}
