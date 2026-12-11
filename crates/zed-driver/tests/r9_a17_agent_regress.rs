//! Regression tests for `A17` WP-E (`agent_api/`, `live_debug/`, `sketchbook/`):
//! - `P1-2`: lossless RFC-8259 UTF-8 JSON escaping across all 4 escapers (`repair_rpc`, `provenance`, `vscode_proto`, `nan_origin`)
//! - `NEW-P1-2`: `evals_score_corpus` uses fixed 31-program denominator for partial slices
//! - `NEW-P1-3`: `sdiff_alpha_unit_digest` is operand-order sensitive (`sub(param, 31) != sub(31, param)`)
//!
//! Verified under 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::Path;

use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

fn load_zed(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel),
    )?)
}

fn assert_4way(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(
        &format!("{tag}.zed"),
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

const RPC_UTF8_DRV: &str = r#"
main() -> (Utf8String, Utf8String, Utf8String, Utf8String) = (
    rpc_escape_json_bytes(Bytes(195, 169)),
    rpc_escape_json_bytes(Bytes(240, 159, 152, 128)),
    rpc_escape_json_bytes(Bytes(195)),
    rpc_escape_json_bytes(Bytes(127)),
);
"#;

const VSP_UTF8_DRV: &str = r#"
main() -> (Utf8String, Utf8String, Utf8String, Utf8String) = (
    vsp_escape_json_bytes(Bytes(195, 169)),
    vsp_escape_json_bytes(Bytes(240, 159, 152, 128)),
    vsp_escape_json_bytes(Bytes(195)),
    vsp_escape_json_bytes(Bytes(127)),
);
"#;

const PROV_UTF8_DRV: &str = r#"
local prov_esc(bs: [int]) -> Utf8String =
    prov_format_fact_addr(ProvNode(
        id: 1, static_hex_bytes: [97, 98], origin_kind: 0,
        span_line: 1, span_col: 1, witness_id: 0, value_bytes: [],
        steps: [ProvStep(kind: ks_key(), int_arg: 0, aux_arg: 0, label_bytes: bs)],
    ));

main() -> (Utf8String, Utf8String, Utf8String, Utf8String) = (
    prov_esc([195, 169]),
    prov_esc([240, 159, 152, 128]),
    prov_esc([195]),
    prov_esc([127]),
);
"#;

const NAN_UTF8_DRV: &str = r#"
local nan_lbl_json(bs: [int]) -> Utf8String = {
    z = NanF64Bits(hi: 0, lo: 0);
    rec = NanOriginRecord(
        recorded: true, event_class: nan_class_nan(), stage_id: 1,
        op_kind: nan_op_div(), span_line: 1, span_col: 1,
        in_a_bits: z, in_b_bits: z, out_bits: z, stage_label_bytes: bs,
    );
    none = NanOriginRecord(
        recorded: false, event_class: 0, stage_id: 0, op_kind: 0,
        span_line: 0, span_col: 0, in_a_bits: z, in_b_bits: z, out_bits: z,
        stage_label_bytes: [],
    );
    nan_origin_to_json(NanPipelineResult(
        debug_enabled: true, final_val: 0.0, final_class: nan_class_nan(),
        final_bits: z, stages_run: 1, first_nan: rec, first_anomaly: none,
    ))
};

main() -> Utf8String = nan_lbl_json([195, 169, 240, 159, 152, 128, 195, 127]);
"#;

#[test]
fn json_escapers_preserve_utf8_and_escape_control_across_all_4_modules() -> TestRes {
    let rpc = load_zed("zed/tooling/agent_api/repair_rpc.zed")?;
    let prov = load_zed("zed/tooling/live_debug/provenance.zed")?;
    let vsp = load_zed("zed/tooling/sketchbook/vscode_proto.zed")?;
    let nan = load_zed("zed/tooling/live_debug/nan_origin.zed")?;

    let want_quoted = "tuple:(str:\"\\\"\\\\u00e9\\\"\",str:\"\\\"\\\\ud83d\\\\ude00\\\"\",str:\"\\\"\\\\ufffd\\\"\",str:\"\\\"\\\\u007f\\\"\")";
    assert_4way(
        "r9_a17_rpc_utf8",
        &format!("{rpc}\n\n{RPC_UTF8_DRV}\n"),
        want_quoted,
    )?;
    assert_4way(
        "r9_a17_vsp_utf8",
        &format!("{vsp}\n\n{VSP_UTF8_DRV}\n"),
        want_quoted,
    )?;

    let want_prov = "tuple:(str:\"ab@[\\\\u00e9]\",str:\"ab@[\\\\ud83d\\\\ude00]\",str:\"ab@[\\\\ufffd]\",str:\"ab@[\\\\u007f]\")";
    assert_4way(
        "r9_a17_prov_utf8",
        &format!("{prov}\n\n{PROV_UTF8_DRV}\n"),
        want_prov,
    )?;

    let nan_full = format!("{nan}\n\n{NAN_UTF8_DRV}\n");
    let rep = verify_differential_with_mode(
        "r9_a17_nan_utf8_exact",
        &nan_full,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_canonical
            .contains("stage_label\\\":\\\"\\\\u00e9\\\\ud83d\\\\ude00\\\\ufffd\\\\u007f\\\"")
    );
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn evals_partial_corpus_and_semantic_diff_noncommutative() -> TestRes {
    let evals = load_zed("zed/tooling/agent_api/evals_harness.zed")?;
    let sdiff = load_zed("zed/tooling/agent_api/semantic_diff.zed")?;

    let driver = r#"
main() -> (int, int, bool) = {
    sub5 = evals_build_31_corpus_run(31).slice(0, 5);
    sc = evals_score_corpus(sub5, 3);

    // Non-commutative subtraction: sub(param, const 31) vs sub(const 31, param).
    g_a = [
        AlphaIrNode(kind: 2, op: 0, imm: 0, in0: -1, in1: -1),
        AlphaIrNode(kind: 1, op: 0, imm: 31, in0: -1, in1: -1),
        AlphaIrNode(kind: 3, op: 2, imm: 0, in0: 0, in1: 1),
    ];
    g_b = [
        AlphaIrNode(kind: 2, op: 0, imm: 0, in0: -1, in1: -1),
        AlphaIrNode(kind: 1, op: 0, imm: 31, in0: -1, in1: -1),
        AlphaIrNode(kind: 3, op: 2, imm: 0, in0: 1, in1: 0),
    ];
    da = sdiff_alpha_unit_digest(g_a, 2, 1);
    db = sdiff_alpha_unit_digest(g_b, 2, 1);
    (sc.total_tasks, sc.pass_at_1_bps, da != db)
};
"#;
    let full = format!("{evals}\n\n{sdiff}\n\n{driver}\n");
    assert_4way(
        "r9_a17_evals_sdiff",
        &full,
        "tuple:(int:5,int:1612,bool:true)",
    )
}
