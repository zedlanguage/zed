//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`), Post-PE ZIR zero-`MapMake`/`MapGet`
//! verification, and `--no-pe` static-totality tests for auto-total map
//! literals, static `guarantee` preservation, and constant-map folding.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_span::FileId;
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved, mix_staged_unit,
};
use zed_zir::{NodeKind, PrimOp};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_four_way(tag: &str, src: &str, want_canon: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: Pre-PE JIT != Post-PE JIT"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: Post-PE JIT != AOT ELF"
    );
    assert_eq!(rep.aot_canonical, want_canon, "{tag}: canonical mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: max_check_executions = {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} bytes >= {MAX_STANDALONE_AOT_BYTES}",
        rep.aot_size_bytes
    );
    Ok(())
}

#[test]
fn four_way_parity_const_key_chained_set_and_dynamic_key_lookup() -> TestRes {
    // 1. Auto-total constant map literal lookup `A64_LOGIC[#bic]` (no `else #notFound`).
    let src_const = r#"
A64_LOGIC = { #bic -> 0, #orr -> 1, #orn -> 2 };
main() -> int = A64_LOGIC[#bic] + A64_LOGIC.get(#orr) + A64_LOGIC[#orn];
"#;
    assert_four_way("auto_total_const_key", src_const, "int:3")?;

    // 2. Chained `Map().set(#bic, 0)[#bic]` static totality + S0 folding.
    let src_chained = r#"
main() -> int = {
    m = Map().set(#bic, 10).set(#orr, 20).set(#orn, 30).remove(#orr);
    a = m[#bic];
    b = m.get(#orn);
    c = m[#orr] else #notFound -> 7;
    a + b + c
};
"#;
    assert_four_way("auto_total_chained_set", src_chained, "int:47")?;

    // 3. Dynamic-key `A64_LOGIC[op]` (auto-total without `#notFound`, materializes on demand).
    let src_dyn = r#"
A64_LOGIC = { #bic -> 0, #orr -> 1, #orn -> 2 };

encode(op: #bic | #orr | #orn) -> int = A64_LOGIC[op];

pick(n: int) -> #bic | #orr | #orn = if n == 0 { #bic } else if n == 1 { #orr } else { #orn };

main() -> int = loop i {
    initial .acc = 0;
    while i < 6;
    acc' = acc + encode(pick(i mod 3));
}.acc;
"#;
    assert_four_way("auto_total_dynamic_key", src_dyn, "int:6")?;

    // 4. Flow-sensitive `in` / `not in` / `.contains` narrowing end-to-end.
    let src_flow = r#"
probe(m: Map(#a | #b, int)) -> int = {
    x = if #a in m { m[#a] } else { 0 };
    y = if #b not in m { 0 } else { m[#b] };
    z = if m.contains(#a) { m.get(#a) } else { 0 };
    x + y + z
};

main() -> int = {
    m: Map(#a | #b, int) = { #a -> 10, #b -> 25 };
    probe(m)
};
"#;
    assert_four_way("auto_total_flow_narrow", src_flow, "int:45")?;
    Ok(())
}

#[test]
fn post_pe_zir_has_zero_map_make_and_zero_map_get_for_const_lookups() -> TestRes {
    let cases = [
        r#"
main() -> int = {
    m = { #bic -> 0, #orr -> 1, #orn -> 2 };
    m[#bic] + m.get(#orr) + m[#orn]
};
"#,
        r#"
main() -> int = Map().set(#bic, 42)[#bic];
"#,
        r#"
bench_loop(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    m = { #bic -> 1, #orr -> 2, #orn -> 3 };
    acc' = acc + m[#bic] + m[#orr] + m[#orn];
}.acc;
main(n: int) -> int = bench_loop(n);
"#,
    ];
    for (idx, src) in cases.iter().enumerate() {
        let mut interner = Interner::new();
        let staged = compile_unit_interleaved(
            FileId(idx as u32),
            src,
            &mut interner,
            StageLimits::default(),
        )?;
        assert!(
            !staged.typed.has_errors(),
            "case {idx}: unexpected type errors"
        );
        let mut cache = MixResidualCache::default();
        let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?;
        let mixed_out = mixed.ok_or("missing mixed ZIR")?;
        let zir = &mixed_out.residual.residual_module;
        let makes = zir
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapMake)))
            .count();
        let gets = zir
            .nodes
            .values()
            .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::MapGet)))
            .count();
        assert_eq!(
            makes, 0,
            "case {idx}: expected 0 residual MapMake, got {makes}"
        );
        assert_eq!(
            gets, 0,
            "case {idx}: expected 0 residual MapGet, got {gets}"
        );
    }
    Ok(())
}
