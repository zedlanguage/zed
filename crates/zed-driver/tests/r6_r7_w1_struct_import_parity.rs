//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) proving runtime execution and static analyses
//! (`record.rs`, `struct_import.rs`, `@erased`, `callLocation`, `taint`)
//! agree identically on multi-hop/diamond struct imports (`R6-R7-U1`)
//! and positional lambda argument binding (`R6-R7-U6`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::erased::{E_ERASED_IMPURE_EXPR, check_unit_erased};
use zed_check::obligations::{CheckBuildPolicy, E_CALL_LOCATION_ESCAPE, check_unit_obligations};
use zed_check::taint::{
    E_TAINT_SINK_VIOLATION, TaintConfig, TaintSinkKind, TaintSinkRule,
    analyze_unit_taint_with_config,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module;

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
fn r6_r7_u1_three_hop_diamond_and_direct_first_four_way_parity() -> TestRes {
    let src = r#"
struct Base { x: int = 111, y: int = 10 }
struct Mid { import Base, x: int = 222 }
struct Sub { import Mid }
struct MidNoDef { import Base, x: int }
struct SubNoDef { import MidNoDef }
struct Left { import Base, x: int = 200 }
struct Right { import Base, x: int = 300 }
struct DiamondLR { import Left, import Right }
struct DiamondRL { import Right, import Left }
struct LeftBare { z: int }
struct RightDef { z: int = 444 }
struct DiamondSecondDef { import LeftBare, import RightDef }
struct DirectFirst { a: int = 10, import Base }

main() -> (int, int, int, int, int, int, int, int, int, int) = (
    Mid().x,
    Sub().x,
    MidNoDef().x,
    SubNoDef().x,
    DiamondLR().x,
    DiamondRL().x,
    DiamondSecondDef().z,
    DirectFirst(a: 42).x,
    DirectFirst(a: 42, x: 99).x,
    DirectFirst(a: 42).y,
);
"#;
    assert_four_way_exact(
        "r6_r7_u1_struct_import_parity",
        src,
        "tuple:(int:222,int:222,int:111,int:111,int:200,int:300,int:444,int:111,int:99,int:10)",
    )
}

#[test]
fn r6_r7_u6_positional_lambda_binding_four_way_parity() -> TestRes {
    let src = r#"
named_fn(a: int, b: int) -> int = a * 10 + b;

main() -> (int, int, int) = {
    local w = (a: int, b: int) -> a * 10 + b;
    (
        ((a: int, b: int) -> a * 10 + b)(b: 1, a: 2),
        w(b: 3, a: 4),
        named_fn(b: 1, a: 2),
    )
};
"#;
    assert_four_way_exact(
        "r6_r7_u6_lambda_positional_parity",
        src,
        "tuple:(int:12,int:34,int:21)",
    )
}

#[test]
fn r6_r7_u1_runtime_matches_erased_call_loc_and_taint_analyses() -> TestRes {
    // 1. Mid overrides impure Base default with pure 222: Sub() is pure at runtime AND statically!
    let erased_ok = r#"
impure_helper() -> int = { out <- 1; 111 };
struct Base { x: int = impure_helper() }
struct Mid { import Base, x: int = 222 }
struct Sub { import Mid }
f() -> int = { @erased local _s = Sub(); 0 };
@diagnostic
d() -> int = Sub().x;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source_with_config(
        FileId(0),
        erased_ok,
        &mut interner,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
    assert!(typed.diags.as_slice().is_empty(), "{:?}", typed.diags);
    let er = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    assert_eq!(
        er.refusals
            .iter()
            .filter(|r| r.code() == E_ERASED_IMPURE_EXPR)
            .count(),
        0,
        "Sub() inheriting Mid's pure override must be pure in @erased: {:?}",
        er.refusals
    );
    let ob = check_unit_obligations(
        &parsed.arena,
        &parsed.top_decls,
        &interner,
        Some(erased_ok),
        CheckBuildPolicy::DEFAULT,
    );
    assert_eq!(
        ob.diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_CALL_LOCATION_ESCAPE)
            .count(),
        0,
        "Sub() inheriting Mid's pure override must be pure in @diagnostic: {:?}",
        ob.diagnostics
    );

    // 2. Mid overrides clean Base default with tainted get_u(): Sub().s MUST fail taint!
    let taint_bad = r#"
get_u() -> Utf8String = "evil" with taint(#untrusted);
mysink(target: Utf8String) -> Utf8String = target;
struct Base { s: Utf8String = "clean" }
struct Mid { import Base, s: Utf8String = get_u() }
struct Sub { import Mid }
bad() -> Utf8String = mysink(Sub().s);
"#;
    let mut tint = Interner::new();
    let (tp, tr, tt) = check_module_source_with_config(
        FileId(0),
        taint_bad,
        &mut tint,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(tp.errors.is_empty() && tr.errors.is_empty() && tt.diags.as_slice().is_empty());
    let cfg = TaintConfig::standard().with_sink(TaintSinkRule {
        name: "mysink".to_owned(),
        kind: TaintSinkKind::Custom,
        clean_arg_slots: vec![0],
        clean_arg_labels: vec!["target".to_owned()],
        check_first_array_elem: false,
        allow_method_call: true,
    });
    let tbl = analyze_unit_taint_with_config(
        &tp.arena,
        &tp.top_decls,
        &tr,
        Some(&tt.selected_calls),
        &tt.effects,
        &tint,
        &cfg,
    );
    assert!(
        tbl.diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_SINK_VIOLATION),
        "Sub() inheriting Mid's tainted override must report E_TAINT_SINK_VIOLATION: {:?}",
        tbl.diags
    );
    let _ = parse_module;
    Ok(())
}
