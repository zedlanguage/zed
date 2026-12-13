//! Integration tests for `R2-04` `prelude-load`: compile-time embedded prelude
//! parsing, framed BLAKE3 content hashing, Tier-4 resolution with user shadowing,
//! explicit manifest prelude-unit injection, and prelude-reach cycle isolation.

use zed_intern::StringInterner;
use zed_resolve::{
    DefKind, EMBEDDED_PRELUDE_EXPORT_NAMES, EMBEDDED_PRELUDE_STRUCT_NAMES, PreludeConfig,
    Resolution, UnitGraph, WorkspaceUnitInput, compute_embedded_prelude_hash,
    compute_prelude_bundle_hash, load_embedded_prelude, load_prelude_units, resolve_unit,
    resolve_workspace_with_prelude,
};
use zed_span::FileId;
use zed_syntax::parse_module;

#[test]
fn embedded_prelude_parses_hashes_deterministically_and_matches_export_table() {
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 100);
    assert_eq!(loaded.units.len(), 8);
    assert_eq!(loaded.units[2].dotted, "prelude.codec");
    assert_eq!(loaded.units[3].dotted, "prelude.codec_bin");
    assert_eq!(loaded.units[4].dotted, "prelude.codec_text");
    assert_eq!(loaded.units[5].dotted, "prelude.algebras");
    assert_eq!(loaded.units[6].dotted, "prelude.linalg");
    assert_eq!(loaded.units[7].dotted, "prelude.text");
    for u in &loaded.units {
        assert!(
            u.parsed.errors.is_empty(),
            "syntax errors in {}: {:?}",
            u.dotted,
            u.parsed.errors
        );
    }

    // Fast-path export constant stays 100% synchronized with `zed/prelude/*.zed`.
    let actual_exports = loaded.exported_names(&interner);
    let expected_exports: Vec<String> = EMBEDDED_PRELUDE_EXPORT_NAMES
        .iter()
        .map(|&s| s.to_owned())
        .collect();
    assert_eq!(actual_exports, expected_exports);

    // Local helpers in `math.zed`, `codec.zed`, and `codec_bin.zed` remain strictly private.
    let abs_nonneg = interner.intern("abs_nonneg");
    let gcd_pos = interner.intern("gcd_pos");
    let codec_rank_min = interner.intern("codec_rank_min");
    let bin_width_bytes = interner.intern("bin_width_bytes");
    let text_endian_tag = interner.intern("text_endian_tag");
    let alg_f_sqrt = interner.intern("alg_f_sqrt");
    let la_sqrt = interner.intern("la_sqrt");
    let linalg_err = interner.intern("LinalgError");
    let diag_struct = interner.intern("Diagonal");
    let spd_struct = interner.intern("Spd");
    let matmul_fn = interner.intern("matmul");
    let solve_fn = interner.intern("solve");
    let cross7_fn = interner.intern("cross7");
    let complex_ty = interner.intern("Complex");
    let quat_ty = interner.intern("Quat");
    let oct_ty = interner.intern("Oct");
    let complex_f64 = interner.intern("ComplexF64");
    let quat_int = interner.intern("QuatInt");
    let oct_f64 = interner.intern("OctF64");
    let conj_fn = interner.intern("conj");
    let csqrt_fn = interner.intern("csqrt");
    let isqrt_fn = interner.intern("isqrt");
    let hypot_fn = interner.intern("hypot");
    let clamp = interner.intern("clamp");
    let ordering = interner.intern("Ordering");
    let pair = interner.intern("Pair");
    let codec = interner.intern("Codec");
    let canonical_codec = interner.intern("CanonicalCodec");
    let lossy_codec = interner.intern("LossyCodec");
    let codec_layer = interner.intern("CodecLayer");
    let codec_meet = interner.intern("codec_class_meet");
    let endian = interner.intern("Endian");
    let bin_width = interner.intern("BinWidth");
    let bin_u32 = interner.intern("bin_u32");
    let bin_uleb128 = interner.intern("bin_uleb128");
    let bin_base64 = interner.intern("bin_base64");
    let invalid_mode = interner.intern("InvalidMode");
    let newline_mode = interner.intern("NewlineMode");
    let csv_quote = interner.intern("CsvQuote");
    let utf8_text = interner.intern("utf8Text");
    let text_lines = interner.intern("textLines");
    let escaped_fn = interner.intern("escaped");
    let iv_empty_fn = interner.intern("interval_set_empty");
    let iv_union_fn = interner.intern("interval_set_union");
    let hex_nib_fn = interner.intern("hex_nibble");
    let int_dec_fn = interner.intern("int_to_dec");
    let int_dec_pos = interner.intern("int_to_dec_pos");
    let bytes_hex_step = interner.intern("bytes_to_hex_step");
    assert!(!loaded.contains_public_value(abs_nonneg));
    assert!(!loaded.contains_public_value(int_dec_pos));
    assert!(!loaded.contains_public_value(bytes_hex_step));
    assert!(!loaded.contains_public_value(gcd_pos));
    assert!(!loaded.contains_public_value(codec_rank_min));
    assert!(!loaded.contains_public_value(bin_width_bytes));
    assert!(!loaded.contains_public_value(text_endian_tag));
    assert!(!loaded.contains_public_value(alg_f_sqrt));
    assert!(!loaded.contains_public_value(la_sqrt));
    assert!(loaded.contains_public_type(linalg_err));
    assert!(loaded.contains_public_struct(diag_struct));
    assert!(loaded.contains_public_struct(spd_struct));
    assert!(loaded.contains_public_value(matmul_fn));
    assert!(loaded.contains_public_value(solve_fn));
    assert!(loaded.contains_public_value(cross7_fn));
    assert!(loaded.contains_public_value(conj_fn));
    assert!(loaded.contains_public_value(csqrt_fn));
    assert!(loaded.contains_public_value(isqrt_fn));
    assert!(loaded.contains_public_value(hypot_fn));
    assert!(loaded.contains_public_type(complex_ty));
    assert!(loaded.contains_public_type(quat_ty));
    assert!(loaded.contains_public_type(oct_ty));
    assert!(loaded.contains_public_struct(complex_f64));
    assert!(loaded.contains_public_struct(quat_int));
    assert!(loaded.contains_public_struct(oct_f64));
    assert!(loaded.contains_public_value(clamp));
    assert!(loaded.contains_public_value(codec_meet));
    assert!(loaded.contains_public_value(bin_u32));
    assert!(loaded.contains_public_value(bin_uleb128));
    assert!(loaded.contains_public_value(bin_base64));
    assert!(loaded.contains_public_value(utf8_text));
    assert!(loaded.contains_public_value(text_lines));
    assert!(loaded.contains_public_value(escaped_fn));
    assert!(!loaded.contains_public_value(iv_empty_fn));
    assert!(!loaded.contains_public_value(iv_union_fn));
    assert!(loaded.contains_public_value(hex_nib_fn));
    assert!(loaded.contains_public_value(int_dec_fn));
    assert!(loaded.contains_public_type(ordering));
    assert!(loaded.contains_public_type(pair));
    assert!(loaded.contains_public_type(codec));
    assert!(loaded.contains_public_type(canonical_codec));
    assert!(loaded.contains_public_type(lossy_codec));
    assert!(loaded.contains_public_type(codec_layer));
    assert!(loaded.contains_public_type(endian));
    assert!(loaded.contains_public_type(bin_width));
    assert!(loaded.contains_public_type(invalid_mode));
    assert!(loaded.contains_public_type(newline_mode));
    assert!(loaded.contains_public_type(csv_quote));
    assert!(loaded.contains_public_struct(pair));
    assert!(loaded.contains_public_struct(codec_layer));
    assert!(!loaded.contains_public_value(pair));
    assert!(!loaded.contains_public_value(codec_layer));
    assert_eq!(
        EMBEDDED_PRELUDE_STRUCT_NAMES,
        &[
            "Banded",
            "CodecLayer",
            "ComplexF64",
            "ComplexInt",
            "Cursor",
            "CursorNode",
            "Diagonal",
            "Hermitian",
            "LowerTriangular",
            "OctF64",
            "OctInt",
            "Orthogonal",
            "Pair",
            "QuatF64",
            "QuatInt",
            "Spd",
            "Symmetric",
            "Unitary",
            "UpperTriangular",
        ]
    );
    assert!(
        zed_resolve::EMBEDDED_PRELUDE_TYPE_NAMES
            .windows(2)
            .all(|w| w[0] < w[1]),
        "EMBEDDED_PRELUDE_TYPE_NAMES must stay strictly sorted"
    );
    let parsed_cfg = loaded.to_prelude_config(&mut interner);
    let fast_cfg = PreludeConfig::embedded_standard(&mut interner);
    assert_eq!(fast_cfg, parsed_cfg);

    // Framed BLAKE3 hash is deterministic and sensitive to any change.
    let h1 = compute_embedded_prelude_hash();
    assert_eq!(h1, loaded.content_hash);
    let alt = compute_prelude_bundle_hash(&[("prelude.core", "x = 1;\n", h1)]);
    assert_ne!(h1, alt);

    // Cover custom `load_prelude_units` with annotations, binds, local struct, and local type.
    let mut i2 = StringInterner::new();
    let custom = load_prelude_units(
        &[(
            &["custom"],
            "custom",
            "@checked\nK = 1;\nlocal L = 2;\nlocal type Hidden = int;\nlocal struct PrivBox { v: int }\n1 + 2;\n",
        )],
        &mut i2,
        0,
    );
    let k = i2.intern("K");
    let l = i2.intern("L");
    let h = i2.intern("Hidden");
    let pb = i2.intern("PrivBox");
    assert!(custom.contains_public_value(k));
    assert!(!custom.contains_public_value(l));
    assert!(!custom.contains_public_type(h));
    assert!(!custom.contains_public_type(pb));
    assert_eq!(custom.units[0].local_types, vec![h, pb]);
}

#[test]
fn unit_prelude_tier4_allows_clean_user_shadowing_for_values_types_and_unit_aliases() {
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 10);
    let cfg = loaded.to_prelude_config(&mut interner);

    let src = "\
clamp(x: int) -> int = x + 1;
type Ordering = int;
main() -> (Ordering, int, int) = (clamp(5), gcd(12, 8), ordering_to_int(#eq));
";
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &cfg);
    assert!(resolved.errors.is_empty(), "errors: {:?}", resolved.errors);

    // User's `clamp` shadows prelude `clamp` (single DefKind::Func, no prelude collision!).
    let clamp_sym = interner.intern("clamp");
    let gcd_sym = interner.intern("gcd");
    let mut saw_user_clamp = false;
    let mut saw_prelude_gcd = false;
    for (_, res) in resolved.expr_resolutions() {
        if let Resolution::Single(def_id) = res
            && let Some(info) = resolved.def(*def_id)
        {
            if info.name == clamp_sym {
                assert_eq!(info.kind, DefKind::Func);
                saw_user_clamp = true;
            }
            if info.name == gcd_sym {
                assert!(matches!(info.kind, DefKind::Prelude { is_func: true }));
                saw_prelude_gcd = true;
            }
        }
    }
    assert!(saw_user_clamp && saw_prelude_gcd);
}

#[test]
fn workspace_explicit_prelude_units_inject_public_exports_and_isolate_prelude_reach() {
    let mut interner = StringInterner::new();
    let mut graph = UnitGraph::new();

    let helper_src = "helper_val = 7;\n";
    let prelude_src = "\
import prel_dep.{helper_val};
local secret = 99;
type Tag = #a | #b;
struct Boxed { v: int }
Boxed.get() -> int = this.v;
prel_fn(x: int) -> int = x + helper_val + secret;
prel_fn(x: f64) -> f64 = x;
shadow_me(x: int) -> int = x * 2;
";
    let main_src = "\
shadow_me(x: int) -> int = x + 100;
type Tag = int;
main() -> (Tag, int, int) = {
    b = Boxed(v: 3);
    (shadow_me(1), prel_fn(5), b.get())
};
";

    let p_helper = parse_module(FileId(0), helper_src, &mut interner);
    let p_prel = parse_module(FileId(1), prelude_src, &mut interner);
    let p_main = parse_module(FileId(2), main_src, &mut interner);
    assert!(p_helper.errors.is_empty() && p_prel.errors.is_empty() && p_main.errors.is_empty());

    // Register `main` FIRST so `order_prelude_first` must reorder prelude & its dep ahead of `main`.
    let u_main = graph.add_unit(vec![interner.intern("main")]);
    let u_prel = graph.add_unit(vec![interner.intern("std"), interner.intern("prel")]);
    let u_helper = graph.add_unit(vec![interner.intern("prel_dep")]);

    let inputs = [
        WorkspaceUnitInput {
            unit: u_main,
            arena: &p_main.arena,
            top_decls: &p_main.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_prel,
            arena: &p_prel.arena,
            top_decls: &p_prel.top_decls,
        },
        WorkspaceUnitInput {
            unit: u_helper,
            arena: &p_helper.arena,
            top_decls: &p_helper.top_decls,
        },
    ];

    let builtin = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace_with_prelude(&mut graph, &inputs, &interner, &builtin, &[u_prel]);
    assert!(ws.errors.is_empty(), "errors: {:?}", ws.errors);

    // Prelude reach (`prel_dep` -> `std.prel`) precedes `main` in `compile_order`.
    let pos_helper = ws
        .compile_order
        .iter()
        .position(|&u| u == u_helper)
        .unwrap();
    let pos_prel = ws.compile_order.iter().position(|&u| u == u_prel).unwrap();
    let pos_main = ws.compile_order.iter().position(|&u| u == u_main).unwrap();
    assert!(pos_helper < pos_prel && pos_prel < pos_main);

    // `local secret` from prelude must NOT leak into `main`!
    let leak_src = "main() -> int = secret;\n";
    let p_leak = parse_module(FileId(3), leak_src, &mut interner);
    let mut g2 = UnitGraph::new();
    let u2_prel = g2.add_unit(vec![interner.intern("std"), interner.intern("prel")]);
    let u2_helper = g2.add_unit(vec![interner.intern("prel_dep")]);
    let u2_leak = g2.add_unit(vec![interner.intern("leak")]);
    let inputs2 = [
        WorkspaceUnitInput {
            unit: u2_prel,
            arena: &p_prel.arena,
            top_decls: &p_prel.top_decls,
        },
        WorkspaceUnitInput {
            unit: u2_helper,
            arena: &p_helper.arena,
            top_decls: &p_helper.top_decls,
        },
        WorkspaceUnitInput {
            unit: u2_leak,
            arena: &p_leak.arena,
            top_decls: &p_leak.top_decls,
        },
    ];
    let ws2 = resolve_workspace_with_prelude(&mut g2, &inputs2, &interner, &builtin, &[u2_prel]);
    assert!(ws2.has_errors(), "local prelude symbol must remain private");

    // Unit alias (`import prel_dep as prel_fn;`) cleanly shadows explicit prelude value!
    let alias_src = "\
import prel_dep as prel_fn;
main() -> int = prel_fn.helper_val;
";
    let p_alias = parse_module(FileId(4), alias_src, &mut interner);
    assert!(p_alias.errors.is_empty());
    let mut g3 = UnitGraph::new();
    let u3_prel = g3.add_unit(vec![interner.intern("std"), interner.intern("prel")]);
    let u3_helper = g3.add_unit(vec![interner.intern("prel_dep")]);
    let u3_alias = g3.add_unit(vec![interner.intern("alias_main")]);
    let inputs3 = [
        WorkspaceUnitInput {
            unit: u3_prel,
            arena: &p_prel.arena,
            top_decls: &p_prel.top_decls,
        },
        WorkspaceUnitInput {
            unit: u3_helper,
            arena: &p_helper.arena,
            top_decls: &p_helper.top_decls,
        },
        WorkspaceUnitInput {
            unit: u3_alias,
            arena: &p_alias.arena,
            top_decls: &p_alias.top_decls,
        },
    ];
    let ws3 = resolve_workspace_with_prelude(&mut g3, &inputs3, &interner, &builtin, &[u3_prel]);
    assert!(
        ws3.errors.is_empty(),
        "unit-alias shadow errors: {:?}",
        ws3.errors
    );
}

#[test]
fn prelude_struct_shadowing_zero_arg_ufcs_and_multi_prelude_overloads() {
    let mut interner = StringInterner::new();
    let loaded = load_embedded_prelude(&mut interner, 20);
    let cfg = loaded.to_prelude_config(&mut interner);

    // Bug #1a: user `struct Pair { x: int }` must own `Pair(x: 1)` without prelude hijacking.
    let s1 = "struct Pair { x: int }\nmake_x() -> int = Pair(x: 1).x;\n";
    let p1 = parse_module(FileId(0), s1, &mut interner);
    let r1 = resolve_unit(&p1.arena, &p1.top_decls, &interner, &cfg);
    assert!(
        r1.errors.is_empty(),
        "struct shadow errors: {:?}",
        r1.errors
    );
    let pair_sym = interner.intern("Pair");
    let mut saw_user_struct = false;
    for (_, res) in r1.expr_resolutions() {
        if let Resolution::Single(def_id) = res
            && let Some(info) = r1.def(*def_id)
            && info.name == pair_sym
        {
            assert_eq!(info.kind, DefKind::Struct);
            saw_user_struct = true;
        }
    }
    assert!(saw_user_struct);

    // Bug #1b: user `type Pair = int;` shadows prelude struct -> `Pair(...)` is unresolved.
    let s2 = "type Pair = int;\nmain() -> int = Pair(first: 1, second: 2).first;\n";
    let p2 = parse_module(FileId(1), s2, &mut interner);
    let r2 = resolve_unit(&p2.arena, &p2.top_decls, &interner, &cfg);
    assert!(
        r2.has_errors(),
        "type alias Pair must shadow prelude struct ctor"
    );

    // Bug #2 (resolve): zero-arg UFCS `42.is_even` records `Resolution::Ufcs`.
    let s3 = "main() -> bool = 42.is_even;\n";
    let p3 = parse_module(FileId(2), s3, &mut interner);
    let r3 = resolve_unit(&p3.arena, &p3.top_decls, &interner, &cfg);
    assert!(r3.errors.is_empty());
    let is_even = interner.intern("is_even");
    assert!(r3.expr_resolutions().any(|(_, r)| matches!(
        r,
        Resolution::Ufcs { method_name, candidates }
            if *method_name == is_even && !r3.overload_candidates(*candidates).is_empty()
    )));

    // Bug #7: multiple explicit prelude units merge overloads across units while yielding to user decls.
    let pa = parse_module(
        FileId(3),
        "ovl(x: int) -> int = x;\ntype T = int;\n",
        &mut interner,
    );
    let pb = parse_module(
        FileId(4),
        "ovl(x: f64) -> f64 = x;\ntype T = bool;\n",
        &mut interner,
    );
    let pm = parse_module(
        FileId(5),
        "main() -> (T, int, f64) = (1, ovl(1), ovl(1.0));\n",
        &mut interner,
    );
    let mut g = UnitGraph::new();
    let ua = g.add_unit(vec![interner.intern("prel_a")]);
    let ub = g.add_unit(vec![interner.intern("prel_b")]);
    let um = g.add_unit(vec![interner.intern("main")]);
    let inputs = [
        WorkspaceUnitInput {
            unit: ua,
            arena: &pa.arena,
            top_decls: &pa.top_decls,
        },
        WorkspaceUnitInput {
            unit: ub,
            arena: &pb.arena,
            top_decls: &pb.top_decls,
        },
        WorkspaceUnitInput {
            unit: um,
            arena: &pm.arena,
            top_decls: &pm.top_decls,
        },
    ];
    let builtin = PreludeConfig::standard(&mut interner);
    let ws = resolve_workspace_with_prelude(&mut g, &inputs, &interner, &builtin, &[ua, ub]);
    assert!(
        ws.errors.is_empty(),
        "multi-prelude overload errors: {:?}",
        ws.errors
    );
    let ovl_sym = interner.intern("ovl");
    let um_res = ws.units.get(um).expect("main resolved");
    let merged_count = (0..u32::try_from(pm.arena.expr_count()).unwrap_or(0))
        .filter_map(|raw| um_res.expr_resolution(zed_syntax::ast::ExprId(raw)))
        .filter_map(|r| match r {
            Resolution::Overload(sid) => ws.overloads.get(*sid),
            _ => None,
        })
        .filter(|set| set.name == ovl_sym)
        .map(|set| set.candidates.len())
        .max()
        .unwrap_or(0);
    assert_eq!(
        merged_count, 2,
        "overloads from both prelude units must merge"
    );
}
