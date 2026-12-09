//! Public codec calls in both syntax modes and rejected wire/value junctions.
#![forbid(unsafe_code)]
use super::*;

#[test]
fn codec_call_modes_and_type_errors() -> TestRes {
    use zed_driver::{CompileConfig, compile_source, verify_differential_with_mode};
    let rep = verify_differential_with_mode(
        "codec_dot",
        "main() -> Any { bin_u8().decode(Bytes(42)) }",
        &OracleConfig::default(),
        zed_syntax::SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, "int:42");
    // Exercise call syntax `decode(...)`, `encode(...)`, `then(...)` and infix `~via~` / `~then~`.
    let call_and_infix = r#"
        main() -> (Any, Any, Any) = {
            local framed = then(bin_length_prefixed(#w1, #big), bin_u8());
            local infixed = bin_length_prefixed(#w1, #big) ~then~ bin_u8();
            (decode(bin_u8(), encode(bin_u8(), 42)),
             decode(framed, Bytes(1, 7)),
             Bytes(1, 9) ~via~ infixed)
        };
    "#;
    let rep_forms =
        verify_differential("codec_call_infix", call_and_infix, &OracleConfig::default())?;
    assert_eq!(rep_forms.kernel_canonical, rep_forms.aot_canonical);
    assert_eq!(rep_forms.aot_canonical, "tuple:(int:42,int:7,int:9)");
    for expr in [
        "bin_u8().then(csv(#rfc4180))",
        "42.via(bin_hex())",
        "bin_u8().encode(\"a\")",
    ] {
        let source = format!("main() -> Any = {expr};");
        let unit = compile_source("codec_mismatch.zed", &source, CompileConfig::default())?;
        assert!(unit.has_errors(), "{expr}");
        assert!(
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
                .contains(E_CODEC_CONTRACT),
            "{expr}"
        );
    }
    // Opaque CodecLayer arguments must fail closed with E_CODEC_CONTRACT on both slots.
    for src in [
        "main(c: CodecLayer) -> Any = decode(c, Bytes(1));",
        "main(c: CodecLayer) -> Any = bin_u8().then(c);",
    ] {
        let unit = compile_source("codec_opaque.zed", src, CompileConfig::default())?;
        assert!(unit.has_errors(), "{src}");
        assert!(
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
                .contains(E_CODEC_CONTRACT),
            "{src}"
        );
    }
    // Wrong arity on codec prelude call is rejected cleanly.
    let bad_arity = compile_source(
        "codec_arity.zed",
        "main() -> Any = decode(bin_u8());",
        CompileConfig::default(),
    )?;
    assert!(bad_arity.has_errors());
    Ok(())
}

#[test]
fn audit_parity_regressions_agree_across_all_four_tiers() -> TestRes {
    // Regression 1: Rat (`ObjTag::AtomPayload` with `INTERNAL_RAT_TAG`) must NOT propagate as a
    // user atom in native codegen; must return `#invalid` across all 4 tiers.
    // Regression 2: Atom propagation on multi-step encode, BigInt param overflow, depth > 3,
    // 2-limb BigInt, Bool operand, and single-binder/wildcard multi-arg atom match.
    let source = r#"
        local match_bind(v: Any) -> Any = match v {
            #badEncoding(info) -> info[0],
            _ -> -1,
        };
        local match_wild(v: Any) -> bool = match v {
            #badEncoding(_) -> true,
            _ -> false,
        };
        main() -> (Any, Any, Any, Any, Any, Any, Any, Any, Any) = {
            local err = bin_fixed_size(2).then(bin_u8()).encode(999);
            local split_lines = lines().encode("a,b".split(","));
            (codec_apply(1, 0, 3r),
             codec_apply(1, 0, true),
             codec_apply(7, 1, 18446744073709551616),
             codec_apply(38, 14, [[[[1]]]]),
             bin_fixed_size(99999999999999999999).decode(Bytes(1)),
             err,
             split_lines,
             match_bind(err),
             match_wild(err))
        };
    "#;
    let rep = verify_differential("codec_audit_parity", source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(
        rep.aot_canonical
            .contains("str:\"a\\nb\\n\",int:0,bool:true"),
        "unexpected canonical output: {}",
        rep.aot_canonical
    );
    Ok(())
}

#[test]
fn standalone_check_unit_rejects_a_mismatched_codec_junction() {
    let source = "main() -> Any = bin_u8().then(csv(#rfc4180));";
    let prepared = zed_driver::prepare_source_with_prelude(source, true);
    let mut interner = Interner::new();
    let parsed = zed_syntax::parse_module_with_prelude(
        zed_span::FileId(0),
        &prepared.source,
        &mut interner,
        zed_syntax::SyntaxMode::Legacy,
        prepared.trusted_prelude_start,
    );
    assert!(parsed.errors.is_empty());
    let prelude = zed_check::standard_prelude_with_collections(&mut interner);
    let resolved = zed_resolve::resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty());
    let typed = zed_check::check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(&prepared.source),
    );
    assert!(
        typed
            .diags
            .as_slice()
            .iter()
            .any(|d| d.code.0 == E_CODEC_CONTRACT)
    );
}

#[test]
fn input_port_via_requires_handling_the_decode_failure() -> TestRes {
    let source = r#"
        main(raw: Bytes) -> Any = {
            local input = raw with portKind(#inStream);
            input.via(bin_u8())
        };
    "#;
    let unit = zed_driver::compile_source("codec_port", source, Default::default())?;
    let diagnostics = unit.render_diagnostics(zed_driver::DiagFormat::Plain);
    assert!(
        diagnostics.contains("unhandled decode failure") && diagnostics.contains("badEncoding"),
        "{diagnostics}"
    );
    Ok(())
}
